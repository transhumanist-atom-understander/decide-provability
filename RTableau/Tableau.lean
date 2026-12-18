import Std.Data.TreeMap
import Std.Data.TreeSet
import RTableau.Model

namespace Tableau

open Notation

/-- A line of a tableau: `A, i` (`A` holds at world `i`) or `irₐj` (world `i` sees world `j`
for the system `a`, the worlds that `□ₐ` is about at `i`). -/
inductive Line
  | fml (i : Nat) (A : Formula)
  | rel (i j : Nat) (a : Nat)
  deriving DecidableEq, Ord

namespace Line

def tex (s : Formula.Style) : Line → String
  | fml i A => s!"{A.render s}, {i}"
  | rel i j a => s!"{i}{s.sees a}{j}"

/-- The order of expansion: rules that don't branch, then rules that start a new world, then
rules that branch. With `late`, the rules that start a world are last: where a world can see a
world above it in place of a new one, that is looked for once all else is on the branch. -/
def priority (late : Bool) : Line → Nat
  | fml _ (∼□[_]_) | fml _ (◇[_]_) => if late then 3 else 1
  | fml _ (∼(_ ⋏ _)) | fml _ (_ ⋎ _) | fml _ (_ 🡒 _) | fml _ (_ 🡘 _) | fml _ (∼(_ 🡘 _)) => 2
  | fml _ (∼(□[_]_ ≺ □[_]_)) | fml _ (∼(□[_]_ ≼ □[_]_)) => 2
  | _ => 0

def before (late : Bool) (l m : Line) : Bool := l.priority late ≤ m.priority late

instance : Repr Line := ⟨fun
  | fml i A, _ => s!"(.fml {i} {A.repr})"
  | rel i j a, _ => s!"(.rel {i} {j} {a})"⟩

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

/-- `out`, and after it the lines `ls`, in the style `s`, as nodes of a `prooftree` of the
`prooftrees` LaTeX package, each nested in the one above at depth `d` on, with what `inside`
adds inside the last. A tree is printed onto the end of what is printed already: as a string
of its own, put in the string of the node above, a node is copied once for each node above. -/
def chain (s : Formula.Style) (ls : List Line) (d : Nat) (inside : String → String) (out : String) :
    String :=
  match ls with
  | [] => inside out
  | l :: ls => chain s ls (d + 1) inside (out ++ s!"\n{"".pushn ' ' (2 * d)}[\{{l.tex s}}") ++ "]"

/-- `out`, and after it the nodes below depth `d`, in the style `s`, with `close` under a closed
branch. -/
def tex (s : Formula.Style) (t : Tree) (d : Nat) (out : String) : String :=
  match t with
  | step _ new t => chain s new d (tex s t (d + new.length)) out
  | split _ n₁ t₁ n₂ t₂ =>
    out |> chain s n₁ d (tex s t₁ (d + n₁.length)) |> chain s n₂ d (tex s t₂ (d + n₂.length))
  | closed .. | cycle .. => out ++ ", close"
  | exhausted => out

/-- `out`, and after it the tree as a Lean term naming the constructors, each node on its own
line at depth `d`. -/
protected def repr (t : Tree) (d : Nat) (out : String) : String :=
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

/-- A branch: its lines, kept as the rules ask about them, a formula by its world and a world by
the worlds it sees and is seen by, so that a rule looks up what it would otherwise go through
every line for. What is kept for a world is in the order it came onto the branch.

A world is of one system, the one that the rule for `¬□ₐ` or `◇ₐ` started it for: every world
that sees it sees it for that system. So a world is above another, or below it, whatever the
systems, and that is what a boxed formula that holds, or a comparison, goes down by. -/
structure Branch where
  lines : Std.TreeSet Line := {}
  /-- For a world, the formulas at it. -/
  fmls : Std.TreeMap Nat (List Formula) := {}
  /-- For a world, the worlds it sees, for whatever system: those below it. -/
  sees : Std.TreeMap Nat (List Nat) := {}
  /-- For a world, the worlds that see it: those above it. -/
  seenBy : Std.TreeMap Nat (List Nat) := {}
  /-- For a world, the system it is seen for. -/
  systems : Std.TreeMap Nat Nat := {}
  /-- The lines `¬□ₐA, i` and `◇ₐA, i` that started no world, `i` seeing a world above it, or
  itself, that will do for one: without Löb's rule. -/
  blocked : List Line := []

namespace Branch

def has (b : Branch) (l : Line) : Bool := b.lines.contains l

def formulas (b : Branch) (i : Nat) : List Formula := b.fmls.getD i []

def below (b : Branch) (i : Nat) : List Nat := b.sees.getD i []

def above (b : Branch) (i : Nat) : List Nat := b.seenBy.getD i []

/-- The system that world `i` is seen for. -/
def system (b : Branch) (i : Nat) : Nat := b.systems.getD i 0

/-- The worlds that `i` sees for the system `a`: those that `□ₐ` is about at `i`. -/
def seen (b : Branch) (i a : Nat) : List Nat := (b.below i).filter (b.system · == a)

/-- The branch with the line `l`. -/
def add (b : Branch) (l : Line) : Branch :=
  if b.has l then b else
  let b := { b with lines := b.lines.insert l }
  match l with
  | .fml i A => { b with fmls := b.fmls.insert i (b.formulas i ++ [A]) }
  | .rel i j a =>
    { b with sees := b.sees.insert i (b.below i ++ [j]), seenBy := b.seenBy.insert j (b.above j ++ [i])
             systems := b.systems.insert j a }

/-- A world not yet on the branch. Worlds are numbered as they are started, each with a formula
at it, so the next is as many as there are. -/
def fresh (b : Branch) : Nat := b.fmls.size

/-- The comparisons at world `i`, as edges. -/
def edges (b : Branch) (i : Nat) : List (Formula × Formula × Formula) := (b.formulas i).filterMap edge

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
strict one, `□ₐA ≺ □ᵦB`, and others that lead from `□ᵦB` back to `□ₐA`. The branch ends with the
lines `new` and had no such world before them, so it is a world where one of them is a
comparison, and only those are searched. -/
def circle (b : Branch) (new : List Line) : Option (Nat × List Formula) :=
  new.findSome? fun
    | .fml i (□[_]_ ≺ □[_]_) | .fml i (□[_]_ ≼ □[_]_) => (Tableau.circle (b.edges i)).map (i, ·)
    | _ => none

/-- Whether the comparison `c` is true at world `i` by what is on the branch: it is on it at
`i` or, since a comparison persists by the rule for that, at a world above `i`. -/
def holds (r : Rules) (b : Branch) (i : Nat) (c : Formula) : Bool :=
  (i :: if r.persistent then b.above i else []).any (b.has <| .fml · c)

/-- Whether the boxed formula `A` is false at world `i` by what is on the branch: `¬A` is on it
at `i` or, with transitivity, at a world below `i`. -/
def fails (r : Rules) (b : Branch) (i : Nat) (A : Formula) : Bool :=
  (i :: if r.transitive then b.below i else []).any (b.has <| .fml · ∼A)

/-- Whether `A → B` is true at world `i` by what is on the branch, for boxed formulas `A` and
`B`: `A` is `B`, or `A` fails there, or `B` is on it at `i` or, with transitivity, at a world
above `i`. A boxed formula that holds at a world then holds at the worlds below it, of whatever
system. -/
def settled (r : Rules) (b : Branch) (i : Nat) (A B : Formula) : Bool :=
  A = B || b.fails r i A || (i :: if r.transitive then b.above i else []).any (b.has <| .fml · B)

/-- A world that `i` can see for the system `a` in place of a new one with `N`, where the rules
let a world see one above it: `i` or a world above it, the nearest there is, that is of system
`a` and has `N`; that has `A` for each `□ₐA` it has, since it comes to see itself; and such
that the boxed formulas and, if they persist, the comparisons of the worlds from below it down
to `i` are on the branch at it or above it, since those worlds come to see all that it sees.
What is on the branch is then true with `i` seeing it, as it is with a new world. -/
def blocker (r : Rules) (b : Branch) (i a : Nat) (N : Formula) : Option Nat :=
  let ups := i :: (b.above i).mergeSort (· ≥ ·)
  ups.find? fun k =>
    b.system k == a && b.has (.fml k N)
    && (b.formulas k).all (fun | □[c]A => c != a || b.has (.fml k A) | _ => true)
    && (ups.filter (· > k)).all fun u => (b.formulas u).all fun
      | □[c]A => (k :: b.above k).any (b.has <| .fml · □[c]A)
      | F => !(r.persistent && (edge F).isSome) || (k :: b.above k).any (b.has <| .fml · F)

/-- The world that `l` has its world see in place of starting one, if the rules let it and
there is one: of `¬□ₐA, i` and `◇ₐA, i`, where a world can see a world above it. -/
def blocks (r : Rules) (b : Branch) : Line → Option Nat
  | .fml i (∼□[a]A) => if r.loops then b.blocker r i a ∼A else none
  | .fml i (◇[a]A) => if r.loops then b.blocker r i a A else none
  | _ => none

end Branch

/-- A list whose rest is not worked out until it is asked for: what a tableau's open branches
are given as, so that the tableau is built no further than the branches that are taken. -/
inductive Lazy (α : Type) where
  | nil
  | cons (first : α) (rest : Thunk (Lazy α))
  deriving Inhabited

namespace Lazy

/-- `as`, and then `bs`, which is not asked for until `as` is done. -/
partial def append (as : Lazy α) (bs : Unit → Lazy α) : Lazy α :=
  match as with
  | nil => bs ()
  | cons a rest => cons a ⟨fun _ => append rest.get bs⟩

/-- What `f` makes of each of `as`, without those that it has made already, or that are in
`seen`: the first of each. -/
partial def distinct [BEq β] (f : α → β) (as : Lazy α) (seen : List β := []) : Lazy β :=
  match as with
  | nil => nil
  | cons a rest =>
    let b := f a
    if seen.contains b then distinct f rest.get seen else cons b ⟨fun _ => distinct f rest.get (b :: seen)⟩

/-- What `f` makes of each of `as`. -/
partial def map (f : α → β) (as : Lazy α) : Lazy β :=
  match as with
  | nil => nil
  | cons a rest => cons (f a) ⟨fun _ => map f rest.get⟩

/-- `as` without its first `n`. -/
partial def drop (as : Lazy α) : Nat → Lazy α
  | 0 => as
  | n + 1 => match as with | nil => nil | cons _ rest => drop rest.get n

/-- All of `as`, worked out. -/
partial def toList (as : Lazy α) : List α :=
  match as with | nil => [] | cons a rest => a :: toList rest.get

end Lazy

/-- What a rule adds to a branch: lines, or the lines that each of two branches gains. -/
inductive Added
  | one (new : List Line)
  | two (new₁ new₂ : List Line)

/-- Priest's rules, with the GL rule for `¬□`, the matching rule for `◇`, and transitivity, each
for the box of a system, the rule that what a world sees for a system is seen for it by the
worlds above that world, and the rules for witness comparisons: what the rule for `l` adds to
the branch; `none` when no
rule applies. A rule with two premises is applied to each, which looks for the other, so
whichever comes second finds the first. -/
def rule (r : Rules) (l : Line) (branch : Branch) : Option Added :=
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
    | (□[b]B ≺ □[c]C) ⋎ ∼□[d]D =>
      if branch.holds r i (□[b]B ≺ □[c]C) || branch.fails r i □[d]D then none
      else two [.fml i (□[b]B ≺ □[c]C)] [.fml i ∼□[d]D]
    | (□[b]B ≼ □[c]C) ⋎ ∼□[d]D =>
      if branch.holds r i (□[b]B ≼ □[c]C) || branch.fails r i □[d]D then none
      else two [.fml i (□[b]B ≼ □[c]C)] [.fml i ∼□[d]D]
    | B ⋎ C => two [.fml i B] [.fml i C]
    | ∼(B ⋎ C) => one [.fml i ∼B, .fml i ∼C]
    | □[b]B 🡒 □[c]C =>
      if branch.settled r i □[b]B □[c]C then none else two [.fml i ∼□[b]B] [.fml i □[c]C]
    | B 🡒 C => two [.fml i ∼B] [.fml i C]
    | ∼(B 🡒 C) => one [.fml i B, .fml i ∼C]
    | B 🡘 C => two [.fml i B, .fml i C] [.fml i ∼B, .fml i ∼C]
    | ∼(B 🡘 C) => two [.fml i B, .fml i ∼C] [.fml i ∼B, .fml i C]
    | □[b]B => found ((branch.seen i b).map (.fml · B))
    | ∼□[b]B => one ([.rel i j b, .fml j ∼B] ++ if r.loeb then [.fml j □[b]B] else [])
    | ◇[b]B => one ([.rel i j b, .fml j B] ++ if r.loeb then [.fml j □[b]∼B] else [])
    | ∼◇[b]B => one [.fml i □[b]∼B]
    /- A comparison that holds: it persists, its first formula holds, and at the world that
    started this one it held already, or its second formula didn't. -/
    | □[b]B ≺ □[c]C | □[b]B ≼ □[c]C =>
      /- Without all three rules for comparisons that doesn't follow. With `total`, the world
      that started this one settles the comparison all the same, so that what the branch
      describes says how it stands there: it holds, or fails as that rule has it fail. -/
      let before := match (branch.above i).max? with
        | some k =>
          if r.traced then
            if branch.holds r k A || branch.fails r k □[c]C then [] else [.fml k (A ⋎ ∼□[c]C)]
          else if r.total && !branch.has (.fml k A) && !branch.has (.fml k ∼A) then [.fml k (A ⋎ ∼A)]
          else []
        | none => []
      found ((if r.persistent then (branch.below i).map (.fml · A) else []) ++ [.fml i □[b]B] ++ before)
    /- A comparison that fails: its first formula doesn't hold, or the converse comparison
    does. -/
    | ∼(□[b]B ≺ □[c]C) =>
      if !r.total || branch.fails r i □[b]B || branch.holds r i (□[c]C ≼ □[b]B) then none
      else two [.fml i ∼□[b]B] [.fml i (□[c]C ≼ □[b]B)]
    | ∼(□[b]B ≼ □[c]C) =>
      if !r.total || branch.fails r i □[b]B || branch.holds r i (□[c]C ≺ □[b]B) then none
      else two [.fml i ∼□[b]B] [.fml i (□[c]C ≺ □[b]B)]
    | _ => none
  /- `i` sees `j` for `a`: `j` has the formulas of the boxed formulas of `a` at `i`, and the
  comparisons at `i`; each world above `i` sees `j` for `a` too, and `i` sees each world below
  `j` for the system that world is of. -/
  | .rel i j a => found <|
      (branch.formulas i).filterMap (fun
        | □[b]B => if b = a then some (.fml j B) else none
        | A => if r.persistent then (edge A).map fun _ => .fml j A else none)
        ++ if r.transitive then
          (branch.above i).map (.rel · j a) ++ (branch.below j).map fun m => .rel i m (branch.system m)
        else []

/-- What the procedure makes of a tableau as it goes: its tree, to print; no more than whether
it closes; or its open branches, for the models they describe. What is below a rule is made by
the procedure, and of a rule that branches, what is below the second branch only if it is
asked for. -/
class Made (α : Type) where
  /-- Of a branch that ends, as a `closed`, `cycle` or `exhausted` tree. -/
  leaf (ends : Tree) (branch : Branch) : α
  step (line : Line) (new : List Line) (below : α) : α
  split (line : Line) (new₁ : List Line) (below₁ : α) (new₂ : List Line) (below₂ : Unit → α) : α

instance : Made Tree where
  leaf t _ := t
  step := .step
  split l n₁ t₁ n₂ t₂ := .split l n₁ t₁ n₂ (t₂ ())

/-- Whether the tableau closes, as `Tree.isClosed` has it of the tree, but with nothing made to
the right of a branch that is open: the tableau is open then, whatever is there. -/
instance : Made Bool where
  leaf t _ := t.isClosed
  step _ _ c := c
  split _ _ c₁ _ c₂ := c₁ && c₂ ()

/-- The open branches, from left to right, with nothing made to the right of one until the
next is asked for. -/
instance : Made (Lazy Branch) where
  leaf t b := if t.isClosed then .nil else .cons b ⟨fun _ => .nil⟩
  step _ _ bs := bs
  split _ _ bs₁ _ bs₂ := bs₁.append bs₂

/-- The procedure below `branch` once the lines `new` are added to it and to `todo`, which is
in the order of expansion: close if there is a clash, or a circle of comparisons, else expand
the first line of `todo`, until none is left. The branch had no clash and no circle before
`new`, or it would have closed, so they are looked for only where `new` can have made one. -/
partial def expand [Made α] [Inhabited α] (r : Rules) (branch : Branch) (new todo : List Line) : α :=
  let branch := new.foldl .add branch
  if let some (i, A) := branch.clash new then Made.leaf (.closed i A) branch else
  if let some (i, cs) := (if r.acyclic then branch.circle new else none) then Made.leaf (.cycle i cs) branch else
  /- The lines of `todo` are older than those of `new`, and come first among their like. -/
  next branch (todo.merge (new.mergeSort (Line.before r.loops)) (Line.before r.loops))
where
  next (branch : Branch) : List Line → α
    /- A line that started no world, for a world above that would do, starts one after all if
    what has come onto the branch since has that world do no longer. -/
    | [] =>
      match branch.blocked.filter fun l => (branch.blocks r l).isNone with
      | [] => Made.leaf .exhausted branch
      | freed => next { branch with blocked := branch.blocked.filter (!freed.contains ·) } freed
    | l :: todo =>
      if (branch.blocks r l).isSome then next { branch with blocked := l :: branch.blocked } todo else
      match rule r l branch with
      | some (.one new) => Made.step l new (expand r branch new todo)
      | some (.two n₁ n₂) => Made.split l n₁ (expand r branch n₁ todo) n₂ fun _ => expand r branch n₂ todo
      | none => next branch todo

/-- What the procedure makes of the tableau for `A` by the rules `r`: of what's below `¬A, 0`. -/
def made (α : Type) [Made α] [Inhabited α] (A : Formula) (r : Rules := {}) : α := expand r {} [.fml 0 ∼A] []

/-- Whether the tableau for `A` closes: `A` is a theorem of R⁻, and of GL if it has no
comparison, if it does, and not a theorem if it doesn't; with boxes of several systems, a
theorem of what holds of any systems, or not. No more of the tableau is built than
its first open branch, if it has one. -/
def closes (A : Formula) (r : Rules := {}) : Bool := made Bool A r

-- The model that an open branch describes: its worlds as a tree, each with the sentence
-- letters the branch has there and an order that the comparisons it has there allow.

/-- An order that satisfies the comparisons `es` of a world, which have no circle: the boxed
formulas they compare, each as early as they allow. A formula is after the
first formula of each strict comparison it is the second of, and no earlier than that of each
other one, which as many rounds as there are formulas see to. -/
def witnessed (es : List (Formula × Formula × Formula)) : List (List Formula) :=
  let formulas := (es.flatMap fun (_, A, B) => [A, B]).eraseDups
  let round (when : List (Formula × Nat)) : List (Formula × Nat) :=
    when.map fun (B, n) => (B, es.foldl (fun n (c, A, B') =>
      if B' = B then max n (((when.lookup A).getD 0) + (match c with | □[_]_ ≺ □[_]_ => 1 | _ => 0)) else n) n)
  let when := formulas.length.repeat round (formulas.map (·, 0))
  (List.range formulas.length).filterMap fun n =>
    match (when.filter (·.2 = n)).map (·.1) with
    | [] => none
    | together => some together

/-- The model that an open branch describes, from world `i` down, as the completeness of the
rules has it: the worlds that each world started below it, the letters that the branch has at a
world holding there and no others, and at each world an order that satisfies the comparisons
the branch has there. What is on the branch is true in it. The model's first world is at
`place`, below the one at `above`. -/
partial def Branch.worlds (r : Rules) (b : Branch) (i : Nat := 0) (place : Nat := 0)
    (way : List (Nat × Nat) := []) : List World :=
  /- The worlds on the way down to `i`, and `i`, each with its place. -/
  let here := (i, place) :: way
  /- The worlds that `i` started: of those that see one of them, it is the last. -/
  let started := (b.below i).filter fun j => (b.above j).max? == some i
  let below := started.foldl (fun ws j => ws ++ b.worlds r j (place + 1 + ws.length) here) []
  /- The highest of the worlds that `i` sees in place of starting one: it sees the others by it. -/
  let back := (b.blocked.filterMap fun l =>
    match l with | .fml j _ => if j = i then b.blocks r l else none | _ => none).min?
  { above := way.head?.map (·.2), last := place + below.length, system := b.system i
    letters := (b.formulas i).filterMap fun | .atom a => some a | _ => none
    compares := if r.ordered then [] else (b.formulas i).filter (edge · |>.isSome)
    back := back.bind fun k => List.lookup k here
    order := if r.ordered then witnessed (b.edges i) else [] } :: below

/-- The models that the open branches of the tableau for `A` describe, the branches from left
to right: none if the tableau closes, and one for branches that describe the same. Each is a
countermodel, a model of R⁻ at whose first world `A` fails, and of a sentence of GL a model of
GL. They are worked out one at a time, the tableau being built as far as the next open branch
when the next model is asked for, and no further: a finite tree, read as the transitive order it generates, each world of the system that
the branch has the worlds above see it for. A letter holds at a world if the
branch has it there. The boxed formulas that come to hold at a world are witnessed in an order
that the comparisons the branch has there allow, and the model has an order only at a world
where that sets some of those before others. -/
def models (A : Formula) (r : Rules := {}) : Lazy Worlds :=
  /- Branches that describe the same are often most of them, and are told apart before their
  orders are worked over, which takes longer than the rest. -/
  let described := (made (Lazy Branch) A r).distinct fun b => (b.worlds r).toArray
  described.distinct fun ws => Worlds.plain (Worlds.trimmed ws r)

end Tableau

/-- A tableau for `sentence`: what the procedure builds below `¬sentence, 0`. -/
structure Tableau where
  sentence : Tableau.Formula
  tree : Tableau.Tree
  /-- The rules it was built by. -/
  rules : Tableau.Rules := {}

namespace Tableau

open Notation

def of (A : Formula) (r : Rules := {}) : Tableau := ⟨A, made Tree A r, r⟩

/-- The tableau as a `prooftree` of the `prooftrees` LaTeX package, in the LaTeX style `s`. -/
def tex (t : Tableau) (s : Formula.Style := .tex) : String :=
  Tree.chain s [.fml 0 ∼t.sentence] 1 (t.tree.tex s 2) "\\begin{prooftree}{not line numbering}"
    ++ "\n\\end{prooftree}\n"

/-- The logic that the tableau decides its sentence in: GL if it has no comparison, and R⁻ if
it has one; and if its boxes are of more than one system, CS, the logic of Carlson and
Smoryński, which is GL for each box with `□ₐA → □ᵦ□ₐA`, or R⁻ over that. -/
def logic (t : Tableau) : String :=
  let whole := match t.sentence.isGL, decide (t.sentence.systems.length ≤ 1) with
    | true, true => "GL"
    | false, true => "R⁻"
    | true, false => "CS"
    | false, false => "R⁻ over CS"
  match t.rules.off with
  | [] => whole
  | off => s!"{whole} without the rules {", ".intercalate off}"

/-- What the tableau shows. A closed tableau is a proof, and an open one a refutation: the
rules are complete for R⁻, and for a sentence of GL they are GL's, and for boxes of several
systems they are complete for the models of those. -/
def claim (t : Tableau) : String :=
  s!"{t.sentence} is {if t.tree.isClosed then "" else "not "}a theorem of {t.logic}"

/-- `t` as a Lean file defining it as `t`. -/
def lean (t : Tableau) : String :=
  let rules := match t.rules.off with
    | [] => ""
    | off => s!"\n  rules := \{ {", ".intercalate (off.map (· ++ " := false"))} }"
  t.tree.repr 2 s!"import RTableau\n\n/-- {t.claim} -/\ndef t : Tableau where\n  sentence := {t.sentence.repr}{rules}\n  tree :=" ++ "\n"

end Tableau
