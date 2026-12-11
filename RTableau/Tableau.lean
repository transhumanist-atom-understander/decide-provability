import Std.Data.TreeMap
import Std.Data.TreeSet
import Std.Data.HashSet
import RTableau.Model
import RTableau.Deadline

namespace Tableau

open Notation

/-- A line of a tableau: `A, i` (`A` holds at world `i`) or `irj` (world `i` sees world `j`). -/
inductive Line
  | fml (i : Nat) (A : Formula)
  | rel (i j : Nat)
  deriving DecidableEq, Ord, Hashable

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

/-- `out`, and after it the lines `ls`, in the style `s`, as nodes of a `prooftree` of the
`prooftrees` LaTeX package, each nested in the one above at depth `d` on, with what `inside`
adds inside the last. A tree is printed onto the end of what is printed already: as a string
of its own, put in the string of the node above, a node is copied once for each node above. -/
def chain (s : Formula.Style) (ls : List Line) (d : Nat) (inside : String → String) (out : String) :
    String :=
  if late () then out else
  match ls with
  | [] => inside out
  | l :: ls => chain s ls (d + 1) inside (out ++ s!"\n{"".pushn ' ' (2 * d)}[\{{l.tex s}}") ++ "]"

/-- `out`, and after it the nodes below depth `d`, in the style `s`, with `close` under a closed
branch. -/
def tex (s : Formula.Style) (t : Tree) (d : Nat) (out : String) : String :=
  if late () then out else
  match t with
  | step _ new t => chain s new d (tex s t (d + new.length)) out
  | split _ n₁ t₁ n₂ t₂ =>
    out |> chain s n₁ d (tex s t₁ (d + n₁.length)) |> chain s n₂ d (tex s t₂ (d + n₂.length))
  | closed .. | cycle .. => out ++ ", close"
  | exhausted => out

/-- `out`, and after it the tree as a Lean term naming the constructors, each node on its own
line at depth `d`. -/
protected def repr (t : Tree) (d : Nat) (out : String) : String :=
  if late () then out else
  let out := out ++ "\n" ++ "".pushn ' ' (2 * d)
  match t with
  | step l new t => t.repr (d + 1) (out ++ s!"(.step {repr l} {lines new}") ++ ")"
  | split l n₁ t₁ n₂ t₂ =>
    t₂.repr (d + 1) (t₁.repr (d + 1) (out ++ s!"(.split {repr l} {lines n₁}") ++ s!" {lines n₂}") ++ ")"
  | closed i A => out ++ s!"(.closed {i} {A.repr})"
  | cycle i cs => out ++ s!"(.cycle {i} [{", ".intercalate (cs.map (·.repr))}])"
  | exhausted => out ++ ".exhausted"
where
  /-- A list of lines, however long, on one line. -/
  lines (ls : List Line) : String := s!"[{", ".intercalate (ls.map fun l => s!"{repr l}")}]"

end Tree

/-- The comparison `c` with the two formulas whose boxes it compares: an edge of the graph that
the order of the boxed formulas at a world must extend. -/
def edge : Formula → Option (Formula × Formula × Formula)
  | □A ≺ □B => some (□A ≺ □B, A, B)
  | □A ≼ □B => some (□A ≼ □B, A, B)
  | _ => none

/-- The comparisons among the lines `branch` at world `i`, as edges. -/
def edges (branch : List Line) (i : Nat) : List (Formula × Formula × Formula) :=
  branch.filterMap fun
    | .fml k c => if k = i then edge c else none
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

/-- A branch: its lines, and with them what the rules ask of it most, so that a rule looks up
what it would otherwise go through every line for. What is kept for a world is in the order
it came onto the branch. -/
structure Branch where
  lines : Std.TreeSet Line := {}
  /-- The last of its worlds. -/
  top : Nat := 0
  /-- For a world, the worlds it sees. -/
  sees : Std.TreeMap Nat (List Nat) := {}
  /-- For a world, the worlds that see it. -/
  seenBy : Std.TreeMap Nat (List Nat) := {}
  /-- For a world, the boxed formulas and the comparisons at it: what a world it sees takes
  from it. -/
  kept : Std.TreeMap Nat (List Formula) := {}

namespace Branch

def has (b : Branch) (l : Line) : Bool := b.lines.contains l

def below (b : Branch) (i : Nat) : List Nat := b.sees.getD i []

def above (b : Branch) (i : Nat) : List Nat := b.seenBy.getD i []

def keeps (b : Branch) (i : Nat) : List Formula := b.kept.getD i []

/-- The branch with the line `l`. -/
def add (b : Branch) (l : Line) : Branch :=
  if b.has l then b else
  let b := { b with lines := b.lines.insert l }
  match l with
  | .rel i j =>
    { b with top := max b.top (max i j), sees := b.sees.insert i (b.below i ++ [j]), seenBy := b.seenBy.insert j (b.above j ++ [i]) }
  | .fml i A =>
    match A with
    | □_ | □_ ≺ □_ | □_ ≼ □_ => { b with kept := b.kept.insert i (b.keeps i ++ [A]) }
    | _ => b

/-- A world not yet on the branch. -/
def fresh (b : Branch) : Nat := b.top + 1

/-- A world `i` where `A, i` and `¬A, i`, or `⊥, i`, are on the branch. The branch ends with
the lines `new` and had no such world before them, so one of those lines is `⊥, i`, or one of
the two, and only those are looked at. -/
def clash (b : Branch) (new : List Line) : Option (Nat × Formula) :=
  new.findSome? fun
    | .fml i ⊥ => some (i, ⊥)
    | .fml i A =>
      if b.has (.fml i ∼A) then some (i, A) else
      match A with
      | ∼B => if b.has (.fml i B) then some (i, B) else none
      | _ => none
    | _ => none

/-- A world with comparisons on the branch that no order satisfies, and those comparisons: a
strict one, `□A ≺ □B`, and others that lead from `□B` back to `□A`. The branch ends with the
lines `new` and had no such world before them, so it is a world where one of them is a
comparison, and only those are searched. -/
def circle (b : Branch) (new : List Line) : Option (Nat × List Formula) :=
  new.findSome? fun
    | .fml i (□_ ≺ □_) | .fml i (□_ ≼ □_) =>
      let es := (b.keeps i).filterMap edge
      es.findSome? fun
        | (□A ≺ □B, _, _) => (path es B A).map fun cs => (i, (□A ≺ □B) :: cs)
        | _ => none
    | _ => none

/-- Whether the comparison `c` is true at world `i` by what is on the branch: it is on it at
`i` or at a world that sees `i`, since a comparison persists. -/
def holds (b : Branch) (i : Nat) (c : Formula) : Bool :=
  (i :: b.above i).any (b.has <| .fml · c)

/-- Whether `□A` is false at world `i` by what is on the branch: `¬□A` is on it at `i` or at a
world that `i` sees. -/
def fails (b : Branch) (i : Nat) (A : Formula) : Bool :=
  (i :: b.below i).any (b.has <| .fml · ∼□A)

/-- Whether `□A → □B` is true at world `i` by what is on the branch: `A` is `B`, or `□A` fails
there, or `□B` is on it at `i` or at a world that sees `i`. A boxed formula that holds at a
world holds at the worlds it sees, since `r` is transitive. -/
def settled (b : Branch) (i : Nat) (A B : Formula) : Bool :=
  A = B || b.fails i A || (i :: b.above i).any (b.has <| .fml · □B)

end Branch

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
  /- Only what is not on the branch yet is added to it. -/
  let found new := match (new.filter (!branch.has ·)).eraseDups with | [] => none | new => one new
  match l with
  | .fml i A =>
    let j := branch.fresh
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
    | ∼□B => one [.rel i j, .fml j ∼B, .fml j □B]
    | ◇B => one [.rel i j, .fml j B, .fml j □∼B]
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
  /- `j` has what `i` keeps for the worlds it sees, the formula of a boxed formula and a
  comparison as it is, and `r` is transitive. -/
  | .rel i j => found <|
      (branch.keeps i).map (fun | □B => .fml j B | A => .fml j A)
        ++ (branch.above i).map (.rel · j) ++ (branch.below j).map (.rel i ·)

/-- What the procedure makes of a tableau as it goes: its tree, or no more than whether it
closes. What is below a rule is made by the procedure, and of a rule that branches, what is
below the second branch only if it is asked for. -/
class Made (α : Type) where
  /-- Of a branch that ends: a `closed`, `cycle` or `exhausted` tree. -/
  leaf : Tree → α
  step (line : Line) (new : List Line) (below : α) : α
  split (line : Line) (new₁ : List Line) (below₁ : α) (new₂ : List Line) (below₂ : Unit → α) : α

instance : Made Tree where
  leaf t := t
  step := .step
  split l n₁ t₁ n₂ t₂ := .split l n₁ t₁ n₂ (t₂ ())

/-- Whether the tableau closes, as `Tree.isClosed` has it of the tree, but with nothing made to
the right of a branch that is open: the tableau is open then, whatever is there. -/
instance : Made Bool where
  leaf t := t.isClosed
  step _ _ c := c
  split _ _ c₁ _ c₂ := c₁ && c₂ ()

/-- The order of expansion. -/
def Line.before (l m : Line) : Bool := l.priority ≤ m.priority

/-- The procedure below `branch` once the lines `new` are added to it and to `todo`, which is
in the order of expansion: close if there is a clash, or a circle of comparisons, else expand
the first line of `todo`, until none is left. The branch had no clash and no circle before
`new`, or it would have closed, so they are looked for only where `new` can have made one. It
asks, each time, whether the deadline has passed, and stops there if so: `within` discards
what it made. -/
partial def expand [Made α] [Inhabited α] (branch : Branch) (new todo : List Line) : α :=
  if late () then Made.leaf .exhausted else
  let branch := new.foldl .add branch
  if let some (i, A) := branch.clash new then Made.leaf (.closed i A) else
  if let some (i, cs) := branch.circle new then Made.leaf (.cycle i cs) else
  /- The lines of `todo` are older than those of `new`, and come first among their like. -/
  next branch (todo.merge (new.mergeSort Line.before) Line.before)
where
  next (branch : Branch) : List Line → α
    | [] => Made.leaf .exhausted
    | l :: todo =>
      match rule l branch with
      | some (.one new) => Made.step l new (expand branch new todo)
      | some (.two n₁ n₂) => Made.split l n₁ (expand branch n₁ todo) n₂ fun _ => expand branch n₂ todo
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
  let when := formulas.length.repeat round (formulas.map (·, 0))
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

def of (A : Formula) : Tableau := ⟨A, expand {} [.fml 0 ∼A] []⟩

/-- Whether the tableau for `A` closes: `(of A).tree.isClosed`, with no more of it built than
its first open branch, if it has one. -/
def closes (A : Formula) : Bool := expand {} [.fml 0 ∼A] []

/-- The tableau as a `prooftree` of the `prooftrees` LaTeX package, in the LaTeX style `s`. -/
def tex (t : Tableau) (s : Formula.Style := .tex) : String :=
  Tree.chain s [.fml 0 ∼t.sentence] 1 (t.tree.tex s 2) "\\begin{prooftree}{not line numbering}"
    ++ "\n\\end{prooftree}\n"

/-- The models that the tableau's open branches describe, the branches from left to right: none
if the tableau closed, and one for branches that describe the same. Each is a countermodel, a
model of R⁻ at whose first world the sentence fails, and of a sentence of GL a model of GL: a
finite tree, read as the transitive order it generates. A letter holds at a world if the branch
has it there. The boxed formulas that come to hold at a world are witnessed in an order that
the comparisons the branch has there allow, and the model has an order only at a world where
that sets some of those before others. It stops, at any branch, if the deadline has passed. -/
def models (t : Tableau) : List Model :=
  (t.tree.openBranches.foldl (fun (found, seen) branch =>
    if late () then (found, seen) else
    let m := (Model.ofBranch (.fml 0 ∼t.sentence :: branch)).trimmed.plain
    if seen.contains m.lean then (found, seen) else (found.push m, seen.insert m.lean))
    ((#[] : Array Model), ({} : Std.HashSet String))).1.toList

/-- The tableau's `models`, each as a Lean term. -/
def modelsLean (t : Tableau) : List String := t.models.map (·.lean)

/-- The tableau's `models`, each as a tree of the `forest` LaTeX package, in the LaTeX style
`s`. -/
def modelsTex (t : Tableau) (s : Formula.Style := .tex) : List String := t.models.map (·.tex s)

/-- The tableau's sentence letters, with a space between them, and on the lines after that the
LaTeX that `print` gives of the tableau, in a LaTeX style, as a Python format string with a
replacement field for each letter, `{0}` for the first: what the wrapper asks for, to put in
each letter as LaTeX has it, `\varphi` for `φ`. -/
def format (t : Tableau) (print : Tableau → Formula.Style → String) : String :=
  " ".intercalate t.sentence.letters ++ "\n" ++ Formula.formatString (print t (.fields t.sentence.letters))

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
  t.tree.repr 2 s!"import RTableau\n\n/-- {t.claim} -/\ndef t : Tableau where\n  sentence := {t.sentence.repr}\n  tree :=" ++ "\n"

/-- Prints the tableau for the sentence `s`, as a Lean file or as `print` has it, or fails with
`s`'s parse error: what the wrapper has Lean evaluate, of a sentence, for all that it wants of
its tableau. With `ms`, the tableau is to be built and printed within that many milliseconds:
it fails with `outOfTime` if that takes longer, and the building stops there. -/
def decide (s : String) (print : Tableau → String := lean) (ms : Nat := 0) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (← within ms fun _ => print (of A))

/-- Prints whether the tableau for the sentence `s` closes, `true` or `false`, or fails with
`s`'s parse error. No more of the tableau is built than its first open branch, if it has one:
a sentence that is not a theorem is often known not to be long before its tableau would be
done. `ms` is as for `decide`. -/
def closed (s : String) (ms : Nat := 0) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (← within ms fun _ => closes A)

/-- Prints the sentence letters of the sentence `s`, with a space between them, and on the next
line `s` in LaTeX, as a Python format string with a replacement field for each letter, as
`format` gives the LaTeX of a tableau, or fails with `s`'s parse error. No tableau is built for
it. -/
def sentenceTex (s : String) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (" ".intercalate A.letters ++ "\n" ++ Formula.formatString (A.render (.fields A.letters)))

end Tableau
