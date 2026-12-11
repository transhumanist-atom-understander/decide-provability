import Std.Data.HashSet
import Lean.Data.PersistentHashMap
import RTableau.Model
import RTableau.Deadline

namespace Tableau

open Notation
open Lean (PersistentHashMap)

/-- A line of a tableau: `A, i` (`A` holds at world `i`) or `irj` (world `i` sees world `j`). -/
inductive Line
  | fml (i : Nat) (A : Formula)
  | rel (i j : Nat)
  deriving DecidableEq, Hashable

namespace Line

def tex (s : Formula.Style) : Line → String
  | fml i A => s!"{A.render s}, {i}"
  | rel i j => s!"{i}r{j}"

/-- The order of expansion: rules that don't branch, then rules that start a new world, then
rules that branch. -/
def priority : Line → Nat
  | fml _ (∼□_) | fml _ (◇_) => 1
  | fml _ (∼(_ ⋏ _)) | fml _ (_ ⋎ _) | fml _ (_ 🡒 _) | fml _ (_ 🡘 _) | fml _ (∼(_ 🡘 _)) => 2
  | fml _ (∼(□_ ≺ □_)) | fml _ (∼(□_ ≼ □_)) => 2
  | _ => 0

instance : Repr Line := ⟨fun
  | fml i A, _ => s!"(.fml {i} {A.repr})"
  | rel i j, _ => s!"(.rel {i} {j})"⟩

end Line

/-- What the procedure builds below a branch. -/
inductive Tree
  /-- A rule that doesn't branch, applied to `line` higher up: the lines it adds, and what's
  below them. -/
  | step (line : Line) (new : List Line) (below : Tree)
  /-- A rule that branches, applied to `line`: the lines each branch gains, and what's below. -/
  | split (line : Line) (new₁ : List Line) (below₁ : Tree) (new₂ : List Line) (below₂ : Tree)
  /-- `A, i` and `¬A, i` are both on the branch, or `A` is `⊥`. -/
  | closed (i : Nat) (A : Formula)
  /-- The comparisons `cs` are on the branch at world `i`, and go round in a circle: each
  compares the second formula of the one before it, the first that of the last, and the first
  is strict. -/
  | cycle (i : Nat) (cs : List Formula)
  /-- No rule applies: the branch is open. -/
  | exhausted
  deriving Inhabited

namespace Tree

def isClosed : Tree → Bool
  | step _ _ t => t.isClosed
  | split _ _ t₁ _ t₂ => t₁.isClosed && t₂.isClosed
  | closed .. | cycle .. => true
  | exhausted => false

/-- The lines below the root of each open branch, oldest first, the branches from left to
right. Like what prints a tree, it stops where the deadline has passed, for `within` to discard
what it gives. -/
def openBranches (t : Tree) : List (List Line) :=
  if late () then [] else
  match t with
  | step _ new t => t.openBranches.map (new ++ ·)
  | split _ n₁ t₁ n₂ t₂ => t₁.openBranches.map (n₁ ++ ·) ++ t₂.openBranches.map (n₂ ++ ·)
  | closed .. | cycle .. => []
  | exhausted => [[]]

/-- `acc`, and after it the lines `ls`, in the style `s`, as nodes of a `prooftree` of the
`prooftrees` LaTeX package, each nested in the one above at depth `d` on, with what `inside`
adds inside the last. A tree is printed onto the end of what is printed already: a node that
was a string of its own, put in the string of the node above, was copied once for each node
above it. -/
def chainTo (s : Formula.Style) (ls : List Line) (d : Nat) (inside : String → String)
    (acc : String) : String :=
  if late () then acc else
  match ls with
  | [] => inside acc
  | l :: ls =>
    (chainTo s ls (d + 1) inside (((acc.push '\n').pushn ' ' (2 * d)) ++ "[{" ++ l.tex s ++ "}")).push ']'

/-- The lines `ls`, in the style `s`, as nodes of a `prooftree` of the `prooftrees` LaTeX
package, each nested in the one above at depth `d` on, with `rest` inside the last. -/
def chain (s : Formula.Style) (ls : List Line) (d : Nat) (rest : String) : String :=
  chainTo s ls d (· ++ rest) ""

/-- `acc`, and after it the nodes below depth `d`, in the style `s`, with `close` under a closed
branch. -/
def texTo (s : Formula.Style) (t : Tree) (d : Nat) (acc : String) : String :=
  if late () then acc else
  match t with
  | step _ new t => chainTo s new d (texTo s t (d + new.length)) acc
  | split _ n₁ t₁ n₂ t₂ =>
    chainTo s n₂ d (texTo s t₂ (d + n₂.length)) (chainTo s n₁ d (texTo s t₁ (d + n₁.length)) acc)
  | closed .. | cycle .. => acc ++ ", close"
  | exhausted => acc

/-- The nodes below depth `d`, in the style `s`, with `close` under a closed branch. -/
def tex (s : Formula.Style) (t : Tree) (d : Nat) : String := texTo s t d ""

/-- The tree as a Lean term naming the constructors, each node on its own line at depth `d`. -/
protected def repr (t : Tree) (d : Nat) : String := go t d ""
where
  /-- `acc`, and the tree after it. -/
  go (t : Tree) (d : Nat) (acc : String) : String :=
    if late () then acc else
    let acc := (acc.push '\n').pushn ' ' (2 * d)
    match t with
    | step l new t => (go t (d + 1) (acc ++ s!"(.step {repr l} {lines new}")).push ')'
    | split l n₁ t₁ n₂ t₂ =>
      (go t₂ (d + 1) (go t₁ (d + 1) (acc ++ s!"(.split {repr l} {lines n₁}") ++ s!" {lines n₂}")).push ')'
    | closed i A => acc ++ s!"(.closed {i} {A.repr})"
    | cycle i cs => acc ++ s!"(.cycle {i} [{", ".intercalate (cs.map (·.repr))}])"
    | exhausted => acc ++ ".exhausted"
  /-- A list of lines, however long, on one line. -/
  lines (ls : List Line) : String := s!"[{", ".intercalate (ls.map fun l => s!"{repr l}")}]"

end Tree

/-- The comparisons among the lines `branch` at world `i`, each with the two formulas whose
boxes it compares: the edges of the graph that the order of the boxed formulas at `i` must
extend. -/
def edges (branch : List Line) (i : Nat) : List (Formula × Formula × Formula) :=
  branch.filterMap fun
    | .fml k (□A ≺ □B) => if k = i then some (□A ≺ □B, A, B) else none
    | .fml k (□A ≼ □B) => if k = i then some (□A ≼ □B, A, B) else none
    | _ => none

/-- Comparisons among `es` that lead from `□A` to `□B`, each comparing the second formula of
the one before: none if `A` is `B`. A formula that has been left is not come back to. -/
def path (es : List (Formula × Formula × Formula)) (A B : Formula) : Option (List Formula) :=
  go es.length es A
where
  go : Nat → List (Formula × Formula × Formula) → Formula → Option (List Formula)
    | 0, _, A => if A = B then some [] else none
    | n + 1, es, A =>
      if A = B then some [] else
      es.findSome? fun (c, A', C) =>
        if A' = A then (go n (es.filter (·.2.1 ≠ A)) C).map (c :: ·) else none

/-- A branch, as the procedure has it: its lines, oldest first, kept by what the rules ask of
them, so that none of it is answered by going through them all. A line's place is how many came
before it. What is kept is shared with the branches that this one splits into, which add to it
without changing it. -/
structure Branch where
  /-- How many lines the branch has: the place of the next. -/
  size : Nat := 0
  /-- The last of its worlds. -/
  top : Nat := 0
  /-- Its lines, each with its place, the first if it is there more than once. -/
  place : PersistentHashMap Line Nat := {}
  /-- For a world `i`, the lines `irj`, latest first, each as its place and `j`. -/
  sees : PersistentHashMap Nat (List (Nat × Nat)) := {}
  /-- For a world `i`, the lines `kri`, latest first, each as its place and `k`. -/
  seenBy : PersistentHashMap Nat (List (Nat × Nat)) := {}
  /-- For a world, the boxed formulas and the comparisons at it, which are what a world that
  it sees takes from it: latest first, each with its place. -/
  kept : PersistentHashMap Nat (List (Nat × Formula)) := {}
  /-- The comparisons, latest first, each with its world. -/
  comparisons : List (Nat × Formula) := []

namespace Branch

/-- Whether the line `l` is on the branch. -/
def has (b : Branch) (l : Line) : Bool := b.place.contains l

/-- The branch with the lines `new` after its own. -/
def add (b : Branch) (new : List Line) : Branch :=
  new.foldl (fun b l =>
    let n := b.size
    let b := { b with size := n + 1, place := if b.place.contains l then b.place else b.place.insert l n }
    match l with
    | .rel i j =>
      { b with
        top := max b.top (max i j)
        sees := b.sees.insert i ((n, j) :: b.sees.findD i [])
        seenBy := b.seenBy.insert j ((n, i) :: b.seenBy.findD j []) }
    | .fml i A =>
      let b := { b with top := max b.top i }
      match A with
      | □_ => { b with kept := b.kept.insert i ((n, A) :: b.kept.findD i []) }
      | □_ ≺ □_ | □_ ≼ □_ =>
        { b with kept := b.kept.insert i ((n, A) :: b.kept.findD i []), comparisons := (i, A) :: b.comparisons }
      | _ => b) b

/-- The worlds that see `i`. -/
def above (b : Branch) (i : Nat) : List Nat := (b.seenBy.findD i []).map (·.2)

/-- The worlds that `i` sees, in the order of the lines that say so. -/
def below (b : Branch) (i : Nat) : List Nat := (b.sees.findD i []).foldl (fun js (_, j) => j :: js) []

/-- A world `i` where `A, i` and `¬A, i`, or `⊥, i`, are on the branch once the lines `new` are
added to it: the one of the first line `¬A, i` or `⊥, i` that makes it so. The branch has no
such world, so that line is a `¬A, i` of the branch with `A, i` in `new`, or it is in `new`. -/
def clash (old : Branch) (new : List Line) : Option (Nat × Formula) :=
  let first := new.foldl (fun (first : Option (Nat × Nat × Formula)) l =>
    match l with
    | .fml i A =>
      match old.place.find? (.fml i ∼A), first with
      | some n, some (m, _) => if m ≤ n then first else some (n, i, A)
      | some n, none => some (n, i, A)
      | none, _ => first
    | _ => first) none
  first.map (·.2) <|>
  new.findSome? fun
    | .fml i ⊥ => some (i, ⊥)
    | .fml i (∼A) => if .fml i A ∈ new || old.has (.fml i A) then some (i, A) else none
    | _ => none

/-- The lines of `new` not yet on the branch. -/
def absent (b : Branch) (new : List Line) : List Line := (new.filter (!b.has ·)).eraseDups

/-- A world not yet on the branch. -/
def fresh (b : Branch) : Nat := b.top + 1

/-- Whether the branch already makes `□A → □B` true at world `i`: `A` is `B`, or `□B` is on it
at `i` or at a world that sees `i`, or `¬□A` is on it at `i` or at a world that `i` sees. A
boxed formula that holds at a world holds at the worlds it sees, since `r` is transitive. -/
def settled (b : Branch) (i : Nat) (A B : Formula) : Bool :=
  A = B || b.has (.fml i □B) || (b.above i).any (b.has <| .fml · □B)
    || b.has (.fml i ∼□A) || (b.below i).any (b.has <| .fml · ∼□A)

/-- Whether the branch already makes the comparison `c` true at world `i`: it is on it at `i`
or at a world that sees `i`, since a comparison persists. -/
def holds (b : Branch) (i : Nat) (c : Formula) : Bool :=
  b.has (.fml i c) || (b.above i).any (b.has <| .fml · c)

/-- Whether the branch already makes `□A` false at world `i`: `¬□A` is on it at `i` or at a
world that `i` sees. -/
def fails (b : Branch) (i : Nat) (A : Formula) : Bool :=
  b.has (.fml i ∼□A) || (b.below i).any (b.has <| .fml · ∼□A)

/-- The comparisons on the branch at world `i`, oldest first, as `Tableau.edges` has them. -/
def edges (b : Branch) (i : Nat) : List (Formula × Formula × Formula) :=
  b.comparisons.foldl (fun es (k, c) =>
    match c with
    | □A ≺ □B | □A ≼ □B => if k = i then (c, A, B) :: es else es
    | _ => es) []

/-- A world with comparisons on the branch that no order satisfies, and those comparisons: a
strict one, `□A ≺ □B`, and others that lead from `□B` back to `□A`. The branch ends with the
lines `new` and had no such world before them, so it is a world where one of them is a
comparison, and only those are searched. -/
def circle (b : Branch) (new : List Line) : Option (Nat × List Formula) :=
  let worlds := new.filterMap fun | .fml i (□_ ≺ □_) | .fml i (□_ ≼ □_) => some i | _ => none
  if worlds.isEmpty then none else
  b.comparisons.reverse.findSome? fun
    | (i, □A ≺ □B) =>
      if i ∈ worlds then (path (b.edges i) B A).map fun cs => (i, (□A ≺ □B) :: cs) else none
    | _ => none

end Branch

/-- The lines still to be expanded, in the order of expansion: by priority, and the oldest
first of those with the same. They are kept by priority, each lot as those to take first and,
latest first, those to take after them. -/
structure Todo where
  first : Array (List Line) := #[[], [], []]
  after : Array (List Line) := #[[], [], []]

namespace Todo

/-- With the lines `new`, which are newer than the others. -/
def add (t : Todo) (new : List Line) : Todo :=
  { t with after := new.foldl (fun after l => after.modify l.priority (l :: ·)) t.after }

/-- The line to expand next, and the others. -/
def pop (t : Todo) : Option (Line × Todo) :=
  (List.range 3).findSome? fun p =>
    match t.first[p]! with
    | l :: ls => some (l, { t with first := t.first.set! p ls })
    | [] =>
      match t.after[p]!.reverse with
      | l :: ls => some (l, { first := t.first.set! p ls, after := t.after.set! p [] })
      | [] => none

end Todo

/-- What a rule adds to a branch: lines, or the lines that each of two branches gains. -/
inductive Added
  | one (new : List Line)
  | two (new₁ new₂ : List Line)

/-- Priest's rules, with the GL rule for `¬□`, the matching rule for `◇`, and transitivity, and
the rules for witness comparisons: what the rule for `l` adds to the branch; `none` when no
rule applies. A rule with two premises is applied to each, which looks for the other, so
whichever comes second finds the first. -/
def rule (l : Line) (branch : Branch) : Option Added :=
  let one new := some (Added.one new)
  let two n₁ n₂ := some (Added.two n₁ n₂)
  let found new := match branch.absent new with | [] => none | new => one new
  match l with
  | .fml i A =>
    match A with
    | ∼∼B => one [.fml i B]
    | B ⋏ C => one [.fml i B, .fml i C]
    | ∼(B ⋏ C) => two [.fml i ∼B] [.fml i ∼C]
    /- Where a comparison started, which the branch may have settled. -/
    | (□B ≺ □C) ⋎ ∼□D =>
      if branch.holds i (□B ≺ □C) || branch.fails i D then none else two [.fml i (□B ≺ □C)] [.fml i ∼□D]
    | (□B ≼ □C) ⋎ ∼□D =>
      if branch.holds i (□B ≼ □C) || branch.fails i D then none else two [.fml i (□B ≼ □C)] [.fml i ∼□D]
    | B ⋎ C => two [.fml i B] [.fml i C]
    | ∼(B ⋎ C) => one [.fml i ∼B, .fml i ∼C]
    | □B 🡒 □C => if branch.settled i B C then none else two [.fml i ∼□B] [.fml i □C]
    | B 🡒 C => two [.fml i ∼B] [.fml i C]
    | ∼(B 🡒 C) => one [.fml i B, .fml i ∼C]
    | B 🡘 C => two [.fml i B, .fml i C] [.fml i ∼B, .fml i ∼C]
    | ∼(B 🡘 C) => two [.fml i B, .fml i ∼C] [.fml i ∼B, .fml i C]
    | □B => found ((branch.below i).map (.fml · B))
    | ∼□B => let j := branch.fresh; one [.rel i j, .fml j ∼B, .fml j □B]
    | ◇B => let j := branch.fresh; one [.rel i j, .fml j B, .fml j □∼B]
    | ∼◇B => one [.fml i □∼B]
    /- A comparison that holds: it persists, its first formula holds, and at the world that
    started this one it held already, or its second formula didn't. -/
    | □B ≺ □C | □B ≼ □C =>
      let before := match (branch.above i).max? with
        | some k => if branch.holds k A || branch.fails k C then [] else [.fml k (A ⋎ ∼□C)]
        | none => []
      found ((branch.below i).map (.fml · A) ++ [.fml i □B] ++ before)
    /- A comparison that fails: its first formula doesn't hold, or the converse comparison
    does. -/
    | ∼(□B ≺ □C) =>
      if branch.fails i B || branch.holds i (□C ≼ □B) then none else two [.fml i ∼□B] [.fml i (□C ≼ □B)]
    | ∼(□B ≼ □C) =>
      if branch.fails i B || branch.holds i (□C ≺ □B) then none else two [.fml i ∼□B] [.fml i (□C ≺ □B)]
    | _ => none
  /- What `j` has for being seen by `i`: the formulas of the boxed formulas at `i` and its
  comparisons, and to be seen by the worlds that see `i`, and `i` to see the worlds that `j`
  sees. They are added as the lines they come of are on the branch, so by those lines' places. -/
  | .rel i j =>
    let fmls := (branch.kept.findD i []).map fun
      | (n, □B) => (n, Line.fml j B)
      | (n, A) => (n, Line.fml j A)
    let up := (branch.seenBy.findD i []).map fun (n, k) => (n, Line.rel k j)
    let down := (branch.sees.findD j []).filterMap fun (n, m) =>
      if m = i then none else some (n, Line.rel i m)
    found (((fmls ++ up ++ down).mergeSort (·.1 ≤ ·.1)).map (·.2))

/-- The procedure below `branch` once the lines `new` are added to it and to `todo`: close if
there is a clash, or a circle of comparisons, else expand the first line of `todo` by priority,
until none is left. The branch had no clash and no circle before `new`, or it would have
closed, so they are looked for only where `new` can have made one. It asks, each time, whether
the deadline has passed, and stops there if so: `within` discards the tree. -/
partial def expand (branch : Branch) (new : List Line) (todo : Todo) : Tree :=
  if late () then .exhausted else
  if let some (i, A) := branch.clash new then .closed i A else
  let branch := branch.add new
  if let some (i, cs) := branch.circle new then .cycle i cs else
  next branch (todo.add new)
where
  next (branch : Branch) (todo : Todo) : Tree :=
    match todo.pop with
    | none => .exhausted
    | some (l, todo) =>
      match rule l branch with
      | some (.one new) => .step l new (expand branch new todo)
      | some (.two n₁ n₂) => .split l n₁ (expand branch n₁ todo) n₂ (expand branch n₂ todo)
      | none => next branch todo

/-- Whether what `expand` builds is closed, with no more built than it takes to know: it is
the same procedure, which keeps nothing of the branches that close, and stops at the first that
doesn't, since the tableau is then open whatever the branches to its right do. -/
partial def closes (branch : Branch) (new : List Line) (todo : Todo) : Bool :=
  if late () then false else
  if (branch.clash new).isSome then true else
  let branch := branch.add new
  if (branch.circle new).isSome then true else
  next branch (todo.add new)
where
  next (branch : Branch) (todo : Todo) : Bool :=
    match todo.pop with
    | none => false
    | some (l, todo) =>
      match rule l branch with
      | some (.one new) => closes branch new todo
      | some (.two n₁ n₂) => closes branch n₁ todo && closes branch n₂ todo
      | none => next branch todo

-- The model that an open branch describes: its worlds as a tree, each with the sentence
-- letters the branch has there and an order that the comparisons it has there allow.

/-- The worlds that the rules for `¬□` and `◇` started from world `i`. The other worlds that
see one of them are older than `i`: they are those that see `i`, by transitivity. -/
def started (branch : List Line) (i : Nat) : List Nat :=
  branch.filterMap fun
    | .rel k j => if k = i && branch.all (fun | .rel m n => n ≠ j || m ≤ i | _ => true) then some j else none
    | _ => none

/-- An order that satisfies the comparisons on the `branch` at world `i`, which have no circle:
the formulas whose boxes they compare, `A` for `□A`, each as early as they allow. A formula is
after the first formula of each strict comparison it is the second of, and no earlier than that
of each other one, which as many rounds as there are formulas see to. -/
def witnessed (branch : List Line) (i : Nat) : List (List Formula) :=
  let es := edges branch i
  let formulas := (es.flatMap fun (_, A, B) => [A, B]).eraseDups
  let round (when : List (Formula × Nat)) : List (Formula × Nat) :=
    when.map fun (B, n) => (B, es.foldl (fun n (c, A, B') =>
      if B' = B then max n (((when.lookup A).getD 0) + (match c with | □_ ≺ □_ => 1 | _ => 0)) else n) n)
  /- A round that changes nothing is the last that does anything. -/
  let rec rounds : Nat → List (Formula × Nat) → List (Formula × Nat)
    | 0, when => when
    | n + 1, when =>
      let next := round when
      if next.map (·.2) == when.map (·.2) then when else rounds n next
  let when := rounds formulas.length (formulas.map (·, 0))
  (List.range formulas.length).filterMap fun n =>
    match (when.filter (·.2 = n)).map (·.1) with
    | [] => none
    | together => some together

namespace Model

/-- The model that the open `branch` describes, from world `i` down, as the completeness of the
rules has it: the worlds that each world started below it, the letters that the branch has at a
world holding there and no others, and at each world an order that satisfies the comparisons
the branch has there. What is on the branch is true in it. -/
partial def ofBranch (branch : List Line) (i : Nat := 0) : Model where
  letters := (branch.filterMap fun
    | .fml k (.atom a) => if k = i then some a else none
    | _ => none).eraseDups
  order := (witnessed branch i).map (·.map fun A => toString (□A))
  sees := (started branch i).map fun j => ofBranch branch j

/-- The model without the orders that order nothing: those of one list, which only put what is
in it before what is not. A branch asks that of no world, so its model can do without. -/
partial def plain (m : Model) : Model :=
  { m with order := if m.order.length ≤ 1 then [] else m.order, sees := m.sees.map plain }

end Model

end Tableau

/-- A tableau for `sentence`: what the procedure builds below `¬sentence, 0`. -/
structure Tableau where
  sentence : Tableau.Formula
  tree : Tableau.Tree

namespace Tableau

open Notation

def of (A : Formula) : Tableau := ⟨A, expand {} [.fml 0 ∼A] {}⟩

/-- The tableau as a `prooftree` of the `prooftrees` LaTeX package, in the LaTeX style `s`. -/
def tex (t : Tableau) (s : Formula.Style := .tex) : String :=
  Tree.chainTo s [.fml 0 ∼t.sentence] 1 (t.tree.texTo s 2) "\\begin{prooftree}{not line numbering}"
    ++ "\n\\end{prooftree}\n"

/-- The boxed formulas that the sentence has comparisons of, each by how it is written: those
that a model of the tableau has in its orders, read once. -/
def boxes (t : Tableau) : Std.HashMap String (Option Formula) :=
  (compared t.sentence).foldl (fun known A =>
    let s := toString (□A)
    if known.contains s then known else known.insert s (Model.boxed? s)) {}
where
  compared : Formula → List Formula
    | .atom _ | ⊥ => []
    | ∼A | □A | ◇A => compared A
    | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => compared A ++ compared B
    | □A ≺ □B | □A ≼ □B => A :: B :: (compared A ++ compared B)

/-- `Model.boxed?`, of a model of a tableau whose `boxes` are `known`: what is among them is
not parsed again, as it otherwise is for each world of each model that has it. -/
def read (known : Std.HashMap String (Option Formula)) (s : String) : Option Formula :=
  match known[s]? with
  | some A => A
  | none => Model.boxed? s

/-- The models that the tableau's open branches describe, the branches from left to right: none
if the tableau closed, and one for branches that describe the same. Each is a countermodel, a
model of R⁻ at whose first world the sentence fails, and of a sentence of GL a model of GL: a
finite tree, read as the transitive order it generates. A letter holds at a world if the branch
has it there. The boxed formulas that come to hold at a world are witnessed in an order that
the comparisons the branch has there allow, and the model has an order only at a world where
that sets some of those before others. It stops, at any branch, if the deadline has passed. -/
def models (t : Tableau) : List Model :=
  let known := t.boxes
  (t.tree.openBranches.foldl (fun (found, told, seen) branch =>
    if late () then (found, told, seen) else
    /- Branches that describe the same are often most of them, and are mostly known by what
    a model is made from, before one is: the lines that say which letters hold where, which
    worlds see which, and what is compared. -/
    let tells := branch.filter fun
      | .fml _ (.atom _) | .fml _ (□_ ≺ □_) | .fml _ (□_ ≼ □_) | .rel .. => true
      | _ => false
    let (again, told) := told.containsThenInsert tells
    if again then (found, told, seen) else
    let m := ((Model.ofBranch (.fml 0 ∼t.sentence :: branch)).trimmed (read known)).plain
    let (again, seen) := seen.containsThenInsert m.lean
    if again then (found, told, seen) else (found.push m, told, seen))
    ((#[] : Array Model), ({} : Std.HashSet (List Line)), ({} : Std.HashSet String))).1.toList

/-- The tableau's `models`, each as a Lean term. -/
def modelsLean (t : Tableau) : List String := t.models.map (·.lean)

/-- The tableau's `models`, each as a tree of the `forest` LaTeX package, in the LaTeX style
`s`. -/
def modelsTex (t : Tableau) (s : Formula.Style := .tex) : List String :=
  let known := t.boxes
  t.models.map (·.tex s (read known))

/-- The LaTeX that `print` gives of the tableau, in a LaTeX style, as a Python format string
with a replacement field for each sentence letter, `{0}` for the first of `t.sentence.letters`:
what the wrapper asks for, to put in each letter as LaTeX has it, `\varphi` for `φ`. -/
def format (t : Tableau) (print : Tableau → Formula.Style → String) : String :=
  Formula.formatString (print t (.fields t.sentence.letters))

/-- What the tableau shows. A closed tableau is a proof, and an open one a refutation: the
rules are complete for R⁻, and for a sentence of GL they are GL's. -/
def claim (t : Tableau) : String :=
  match t.tree.isClosed, t.sentence.isGL with
  | true, true => s!"{t.sentence} is a theorem of GL"
  | true, false => s!"{t.sentence} is a theorem of R⁻"
  | false, true => s!"{t.sentence} is not a theorem of GL"
  | false, false => s!"{t.sentence} is not a theorem of R⁻"

/-- `t` as a Lean file defining it as `t`. -/
def lean (t : Tableau) : String :=
  Tree.repr.go t.tree 2
    s!"import RTableau\n\n/-- {t.claim} -/\ndef t : Tableau where\n  sentence := {t.sentence.repr}\n  tree :=" ++ "\n"

/-- `format`, with the tableau's sentence letters on a line before it, a space between them:
the letters that the fields of the format string are for, as `Model.format` gives a model's. -/
def lettered (t : Tableau) (print : Tableau → Formula.Style → String) : String :=
  " ".intercalate t.sentence.letters ++ "\n" ++ t.format print

/-! What the wrapper has `decide` print of a tableau, each quoted, and each a name: the REPL
takes longer to read what it is to evaluate than to evaluate it, and twice as long if that is
written out where it is asked for. -/
namespace Quoted

/-- `lean`, quoted. -/
def lean (t : Tableau) : String := quote t.lean

/-- The tableau's `tex`, `lettered` and quoted. -/
def tex (t : Tableau) : String := quote (t.lettered fun t s => t.tex s)

/-- The tableau's `modelsLean`, with an empty line between them, quoted. -/
def modelsLean (t : Tableau) : String := quote ("\n\n".intercalate t.modelsLean)

/-- The tableau's `modelsTex`, each of which ends its last line, `lettered` and quoted. -/
def modelsTex (t : Tableau) : String := quote (t.lettered fun t s => "\n".intercalate (t.modelsTex s))

end Quoted

/-- Prints the tableau for the sentence `s`, as a Lean file or as `print` has it, or fails with
`s`'s parse error: what the wrapper has Lean evaluate, of a sentence, for all that it wants of
its tableau. With `ms`, the tableau is to be built and printed within that many milliseconds:
it fails with `outOfTime` if that takes longer, and the building stops there. -/
def decide (s : String) (print : Tableau → String := lean) (ms : Nat := 0) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (← within ms fun _ => print (of A))

/-- Prints whether the tableau for the sentence `s` closes, `true` or `false`, or fails with
`s`'s parse error: what the wrapper has Lean evaluate to know whether a sentence is a theorem.
It is what `decide s (toString ·.tree.isClosed)` prints, but the tableau is not kept, and is
built only as far as its first open branch, so a sentence that is not a theorem can be known
not to be long before its tableau would be done. `ms` is as for `decide`. -/
def closed (s : String) (ms : Nat := 0) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (← within ms fun _ => closes {} [.fml 0 ∼A] {})

/-- Prints the sentence `s` in LaTeX, as a Python format string with a replacement field for
each sentence letter, as `format` gives the LaTeX of a tableau, or fails with `s`'s parse
error. No tableau is built for it. -/
def sentenceTex (s : String) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (Formula.formatString (A.render (.fields A.letters)))

/-- Prints the sentence letters of the sentence `s`, with a space between them, and on the next
line what `sentenceTex` prints of it, or fails with `s`'s parse error: what the wrapper has Lean
evaluate for the LaTeX of a sentence, the format string and what its fields are for at once. -/
def sentenceFormat (s : String) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (" ".intercalate A.letters ++ "\n" ++ Formula.formatString (A.render (.fields A.letters)))

/-- Prints the sentence letters of the sentence `s`, each once, in the order they first come
in, with a space between them, or fails with `s`'s parse error: what the wrapper has Lean
evaluate for the letters that the fields of a format string are for. -/
def letters (s : String) : IO Unit := do
  IO.print (" ".intercalate (← IO.ofExcept (Formula.parse s)).letters)

end Tableau
