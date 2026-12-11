import RTableau.Model
import RTableau.Deadline

namespace Tableau

open Notation

/-- A line of a tableau: `A, i` (`A` holds at world `i`) or `irₐj` (world `i` sees world `j`
for the system `a`, the worlds that `□ₐ` is about at `i`). -/
inductive Line
  | fml (i : Nat) (A : Formula)
  | rel (i j : Nat) (a : Nat)
  deriving DecidableEq

namespace Line

def tex (s : Formula.Style) : Line → String
  | fml i A => s!"{A.render s}, {i}"
  | rel i j a => s!"{i}{s.sees a}{j}"

/-- The order of expansion: rules that don't branch, then rules that start a new world, then
rules that branch. -/
def priority : Line → Nat
  | fml _ (∼□[_]_) | fml _ (◇[_]_) => 1
  | fml _ (∼(_ ⋏ _)) | fml _ (_ ⋎ _) | fml _ (_ 🡒 _) | fml _ (_ 🡘 _) | fml _ (∼(_ 🡘 _)) => 2
  | fml _ (∼(□[_]_ ≺ □[_]_)) | fml _ (∼(□[_]_ ≼ □[_]_)) => 2
  | _ => 0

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

/-- The lines `ls`, in the style `s`, as nodes of a `prooftree` of the `prooftrees` LaTeX
package, each nested in the one above at depth `d` on, with `rest` inside the last. -/
def chain (s : Formula.Style) (ls : List Line) (d : Nat) (rest : String) : String :=
  if late () then "" else
  match ls with
  | [] => rest
  | l :: ls => s!"\n{"".pushn ' ' (2 * d)}[\{{l.tex s}}{chain s ls (d + 1) rest}]"

/-- The nodes below depth `d`, in the style `s`, with `close` under a closed branch. -/
def tex (s : Formula.Style) (t : Tree) (d : Nat) : String :=
  if late () then "" else
  match t with
  | step _ new t => chain s new d (tex s t (d + new.length))
  | split _ n₁ t₁ n₂ t₂ =>
    chain s n₁ d (tex s t₁ (d + n₁.length)) ++ chain s n₂ d (tex s t₂ (d + n₂.length))
  | closed .. | cycle .. => ", close"
  | exhausted => ""

/-- The tree as a Lean term naming the constructors, each node on its own line at depth `d`. -/
protected def repr (t : Tree) (d : Nat) : String :=
  if late () then "" else
  "\n" ++ "".pushn ' ' (2 * d) ++ match t with
  | step l new t => s!"(.step {repr l} {lines new}{t.repr (d + 1)})"
  | split l n₁ t₁ n₂ t₂ => s!"(.split {repr l} {lines n₁}{t₁.repr (d + 1)} {lines n₂}{t₂.repr (d + 1)})"
  | closed i A => s!"(.closed {i} {A.repr})"
  | cycle i cs => s!"(.cycle {i} [{", ".intercalate (cs.map (·.repr))}])"
  | exhausted => ".exhausted"
where
  /-- A list of lines, however long, on one line. -/
  lines (ls : List Line) : String := s!"[{", ".intercalate (ls.map fun l => s!"{repr l}")}]"

end Tree

/-- A world `i` where `A, i` and `¬A, i`, or `⊥, i`, are on the branch: the one of the first
line `¬A, i` or `⊥, i` that makes it so. The branch is `old` and then `new`, and `old` has no
such world, so that line is a `¬A, i` of `old` with `A, i` in `new`, or it is in `new`. -/
def clash (old new : List Line) : Option (Nat × Formula) :=
  (old.findSome? fun
    | .fml i (∼A) => if .fml i A ∈ new then some (i, A) else none
    | _ => none) <|>
  new.findSome? fun
    | .fml i ⊥ => some (i, ⊥)
    | .fml i (∼A) => if .fml i A ∈ new || .fml i A ∈ old then some (i, A) else none
    | _ => none

/-- The lines of `new` not yet on the branch. -/
def absent (branch new : List Line) : List Line := (new.filter (· ∉ branch)).eraseDups

/-- A world not yet on the branch. -/
def fresh (branch : List Line) : Nat :=
  branch.foldl (fun j => fun | .fml i _ => max j i | .rel i k _ => max j (max i k)) 0 + 1

/-- Whether world `i` is above world `j` on the branch: it sees it, for one system or another.
What is witnessed at a world is witnessed at the worlds below it, whatever system they are
of: a boxed formula that holds, of any system, and a comparison. -/
def over (branch : List Line) (i j : Nat) : Bool :=
  branch.any fun | .rel k m _ => k = i && m = j | _ => false

/-- Whether the branch already makes `A → B` true at world `i`, for boxed formulas `A` and `B`:
`A` is `B`, or `B` is on it at `i` or at a world above `i`, or `¬A` is on it at `i` or at a
world below `i`. A boxed formula that holds at a world holds at the worlds below it. -/
def settled (branch : List Line) (i : Nat) (A B : Formula) : Bool :=
  A = B || branch.any fun
    | .fml k (∼C) => C = A && (k = i || over branch i k)
    | .fml k C => C = B && (k = i || over branch k i)
    | _ => false

/-- Whether the branch already makes the comparison `c` true at world `i`: it is on it at `i`
or at a world above `i`, since a comparison persists. -/
def holds (branch : List Line) (i : Nat) (c : Formula) : Bool :=
  branch.any fun
    | .fml k A => A = c && (k = i || over branch k i)
    | _ => false

/-- Whether the branch already makes the boxed formula `A` false at world `i`: `¬A` is on it at
`i` or at a world below `i`. -/
def fails (branch : List Line) (i : Nat) (A : Formula) : Bool :=
  branch.any fun
    | .fml k (∼C) => C = A && (k = i || over branch i k)
    | _ => false

/-- The comparisons on the branch at world `i`, each with the two boxed formulas it compares:
the edges of the graph that the order of the boxed formulas at `i` must extend. -/
def edges (branch : List Line) (i : Nat) : List (Formula × Formula × Formula) :=
  branch.filterMap fun
    | .fml k (□[a]A ≺ □[b]B) => if k = i then some (□[a]A ≺ □[b]B, □[a]A, □[b]B) else none
    | .fml k (□[a]A ≼ □[b]B) => if k = i then some (□[a]A ≼ □[b]B, □[a]A, □[b]B) else none
    | _ => none

/-- Comparisons among `es` that lead from the boxed formula `A` to `B`, each comparing the second formula of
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

/-- A world with comparisons on the branch that no order satisfies, and those comparisons: a
strict one, `□ₐA ≺ □ᵦB`, and others that lead from `□ᵦB` back to `□ₐA`. The branch ends with the
lines `new` and had no such world before them, so it is a world where one of them is a
comparison, and only those are searched. -/
def circle (branch new : List Line) : Option (Nat × List Formula) :=
  let worlds := new.filterMap fun | .fml i (□[_]_ ≺ □[_]_) | .fml i (□[_]_ ≼ □[_]_) => some i | _ => none
  if worlds.isEmpty then none else
  branch.findSome? fun
    | .fml i (□[a]A ≺ □[b]B) =>
      if i ∈ worlds then (path (edges branch i) □[b]B □[a]A).map fun cs => (i, (□[a]A ≺ □[b]B) :: cs) else none
    | _ => none

/-- Priest's rules, with the GL rule for `¬□`, the matching rule for `◇`, and transitivity, each
for the box of a system, the rule that what a world sees for a system is seen for it by the
worlds that see that world for any, and the rules for witness comparisons: the tree below `l`, given what's below the new lines of a
branch; `none` when no rule applies. A rule with two premises is applied to each, which looks
for the other, so whichever comes second finds the first. -/
def rule (l : Line) (branch : List Line) (below : List Line → Tree) : Option Tree :=
  let one new := some (Tree.step l new (below new))
  let two n₁ n₂ := some (Tree.split l n₁ (below n₁) n₂ (below n₂))
  let found new := if (absent branch new).isEmpty then none else one (absent branch new)
  match l with
  | .fml i A =>
    let j := fresh branch
    /- The worlds above `i`, the worlds below it, and those of them that `i` sees for the
    system `a`. -/
    let above := branch.filterMap fun | .rel k m _ => if m = i then some k else none | _ => none
    let under := branch.filterMap fun | .rel k m _ => if k = i then some m else none | _ => none
    let seen (a : Nat) := branch.filterMap fun | .rel k m b => if k = i && b = a then some m else none | _ => none
    match A with
    | ∼∼B => one [.fml i B]
    | B ⋏ C => one [.fml i B, .fml i C]
    | ∼(B ⋏ C) => two [.fml i ∼B] [.fml i ∼C]
    /- Where a comparison started, which the branch may have settled. -/
    | (□[b]B ≺ □[c]C) ⋎ ∼□[d]D =>
      if holds branch i (□[b]B ≺ □[c]C) || fails branch i □[d]D then none
      else two [.fml i (□[b]B ≺ □[c]C)] [.fml i ∼□[d]D]
    | (□[b]B ≼ □[c]C) ⋎ ∼□[d]D =>
      if holds branch i (□[b]B ≼ □[c]C) || fails branch i □[d]D then none
      else two [.fml i (□[b]B ≼ □[c]C)] [.fml i ∼□[d]D]
    | B ⋎ C => two [.fml i B] [.fml i C]
    | ∼(B ⋎ C) => one [.fml i ∼B, .fml i ∼C]
    | □[b]B 🡒 □[c]C =>
      if settled branch i □[b]B □[c]C then none else two [.fml i ∼□[b]B] [.fml i □[c]C]
    | B 🡒 C => two [.fml i ∼B] [.fml i C]
    | ∼(B 🡒 C) => one [.fml i B, .fml i ∼C]
    | B 🡘 C => two [.fml i B, .fml i C] [.fml i ∼B, .fml i ∼C]
    | ∼(B 🡘 C) => two [.fml i B, .fml i ∼C] [.fml i ∼B, .fml i C]
    | □[b]B => found ((seen b).map (.fml · B))
    | ∼□[b]B => one [.rel i j b, .fml j ∼B, .fml j □[b]B]
    | ◇[b]B => one [.rel i j b, .fml j B, .fml j □[b]∼B]
    | ∼◇[b]B => one [.fml i □[b]∼B]
    /- A comparison that holds: it persists, its first formula holds, and at the world that
    started this one it held already, or its second formula didn't. -/
    | □[b]B ≺ □[c]C | □[b]B ≼ □[c]C =>
      let before := match above.max? with
        | some k => if holds branch k A || fails branch k □[c]C then [] else [.fml k (A ⋎ ∼□[c]C)]
        | none => []
      found (under.map (.fml · A) ++ [.fml i □[b]B] ++ before)
    /- A comparison that fails: its first formula doesn't hold, or the converse comparison
    does. -/
    | ∼(□[b]B ≺ □[c]C) =>
      if fails branch i □[b]B || holds branch i (□[c]C ≼ □[b]B) then none
      else two [.fml i ∼□[b]B] [.fml i (□[c]C ≼ □[b]B)]
    | ∼(□[b]B ≼ □[c]C) =>
      if fails branch i □[b]B || holds branch i (□[c]C ≺ □[b]B) then none
      else two [.fml i ∼□[b]B] [.fml i (□[c]C ≺ □[b]B)]
    | _ => none
  /- `i` sees `j` for `a`: so does each world that sees `i`, for any system, and `i` sees, for
  each system, what `j` sees for it. -/
  | .rel i j a => found <| branch.flatMap fun
      | .fml k A =>
        match A with
        | □[b]B => if k = i && b = a then [.fml j B] else []
        | □[_]_ ≺ □[_]_ | □[_]_ ≼ □[_]_ => if k = i then [.fml j A] else []
        | _ => []
      | .rel k m b => if m = i then [.rel k j a] else if k = j then [.rel i m b] else []

/-- The procedure below `branch` (oldest line first) once the lines `new` are added to it and
to `todo`: close if there is a clash, or a circle of comparisons, else expand the first line of
`todo` by priority, until none is left. The branch had no clash and no circle before `new`, or
it would have closed, so they are looked for only where `new` can have made one. It asks, each
time, whether the deadline has passed, and stops there if so: `within` discards the tree. -/
partial def expand (branch new todo : List Line) : Tree :=
  if late () then .exhausted else
  if let some (i, A) := clash branch new then .closed i A else
  if let some (i, cs) := circle (branch ++ new) new then .cycle i cs else
  next (branch ++ new) (todo ++ new)
where
  next (branch todo : List Line) : Tree :=
    match todo.mergeSort (·.priority ≤ ·.priority) with
    | [] => .exhausted
    | l :: todo =>
      match rule l branch (expand branch · todo) with
      | some t => t
      | none => next branch todo

-- The model that an open branch describes: its worlds as a tree, each with the sentence
-- letters the branch has there and an order that the comparisons it has there allow.

/-- The worlds that the rules for `¬□` and `◇` started from world `i`, each with the system it
was started for. The other worlds that see one of them are older than `i`: they are those that
see `i`, and they see it for the same system. -/
def started (branch : List Line) (i : Nat) : List (Nat × Nat) :=
  branch.filterMap fun
    | .rel k j a => if k = i && branch.all (fun | .rel m n _ => n ≠ j || m ≤ i | _ => true) then some (j, a) else none
    | _ => none

/-- An order that satisfies the comparisons on the `branch` at world `i`, which have no circle:
the boxed formulas they compare, each as early as they allow. A formula is
after the first formula of each strict comparison it is the second of, and no earlier than that
of each other one, which as many rounds as there are formulas see to. -/
def witnessed (branch : List Line) (i : Nat) : List (List Formula) :=
  let es := edges branch i
  let formulas := (es.flatMap fun (_, A, B) => [A, B]).eraseDups
  let round (when : List (Formula × Nat)) : List (Formula × Nat) :=
    when.map fun (B, n) => (B, es.foldl (fun n (c, A, B') =>
      if B' = B then max n (((when.lookup A).getD 0) + (match c with | □[_]_ ≺ □[_]_ => 1 | _ => 0)) else n) n)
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
partial def ofBranch (branch : List Line) (i : Nat := 0) (system : Nat := 0) : Model where
  system
  letters := (branch.filterMap fun
    | .fml k (.atom a) => if k = i then some a else none
    | _ => none).eraseDups
  order := (witnessed branch i).map (·.map toString)
  sees := (started branch i).map fun (j, a) => ofBranch branch j a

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

def of (A : Formula) : Tableau := ⟨A, expand [] [.fml 0 ∼A] []⟩

/-- The tableau as a `prooftree` of the `prooftrees` LaTeX package, in the LaTeX style `s`. -/
def tex (t : Tableau) (s : Formula.Style := .tex) : String :=
  "\\begin{prooftree}{not line numbering}" ++ Tree.chain s [.fml 0 ∼t.sentence] 1 (t.tree.tex s 2)
    ++ "\n\\end{prooftree}\n"

/-- The models that the tableau's open branches describe, the branches from left to right: none
if the tableau closed, and one for branches that describe the same. Each is a countermodel, a
model of R⁻ at whose first world the sentence fails, and of a sentence of GL a model of GL: a
finite tree, read as the transitive order it generates, each world of the system that the
branch has the worlds above see it for. A letter holds at a world if the branch
has it there. The boxed formulas that come to hold at a world are witnessed in an order that
the comparisons the branch has there allow, and the model has an order only at a world where
that sets some of those before others. It stops, at any branch, if the deadline has passed. -/
def models (t : Tableau) : List Model :=
  (t.tree.openBranches.map fun branch =>
    if late () then {} else (Model.ofBranch (.fml 0 ∼t.sentence :: branch)).trimmed.plain).foldl
    (fun found m => if late () || found.any (·.lean == m.lean) then found else found ++ [m]) []

/-- The tableau's `models`, each as a Lean term. -/
def modelsLean (t : Tableau) : List String := t.models.map (·.lean)

/-- The tableau's `models`, each as a tree of the `forest` LaTeX package, in the LaTeX style
`s`. -/
def modelsTex (t : Tableau) (s : Formula.Style := .tex) : List String := t.models.map (·.tex s)

/-- The LaTeX that `print` gives of the tableau, in a LaTeX style, as a Python format string
with a replacement field for each sentence letter, `{0}` for the first of `t.sentence.letters`:
what the wrapper asks for, to put in each letter as LaTeX has it, `\varphi` for `φ`. -/
def format (t : Tableau) (print : Tableau → Formula.Style → String) : String :=
  Formula.formatString (print t (.fields t.sentence.letters))

/-- The logic that the tableau decides its sentence in: GL if it has no comparison, and R⁻ if
it has one; and if its boxes are of more than one system, CS, the logic of Carlson and
Smoryński, which is GL for each box with `□ₐA → □ᵦ□ₐA`, or R⁻ over that. -/
def logic (t : Tableau) : String :=
  match t.sentence.isGL, decide (t.sentence.systems.length ≤ 1) with
  | true, true => "GL"
  | false, true => "R⁻"
  | true, false => "CS"
  | false, false => "R⁻ over CS"

/-- What the tableau shows. A closed tableau is a proof, and an open one a refutation: the
rules are complete for R⁻, and for a sentence of GL they are GL's, and for boxes of several
systems they are complete for the models of those. -/
def claim (t : Tableau) : String :=
  s!"{t.sentence} is {if t.tree.isClosed then "" else "not "}a theorem of {t.logic}"

/-- `t` as a Lean file defining it as `t`. -/
def lean (t : Tableau) : String :=
  s!"import RTableau\n\n/-- {t.claim} -/\ndef t : Tableau where\n  sentence := {t.sentence.repr}\n  tree :={t.tree.repr 2}\n"

/-- Prints the tableau for the sentence `s`, as a Lean file or as `print` has it, or fails with
`s`'s parse error: what the wrapper has Lean evaluate, of a sentence, for all that it wants of
its tableau. With `ms`, the tableau is to be built and printed within that many milliseconds:
it fails with `outOfTime` if that takes longer, and the building stops there. -/
def decide (s : String) (print : Tableau → String := lean) (ms : Nat := 0) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (← within ms fun _ => print (of A))

/-- Prints the sentence `s` in LaTeX, as a Python format string with a replacement field for
each sentence letter, as `format` gives the LaTeX of a tableau, or fails with `s`'s parse
error. No tableau is built for it. -/
def sentenceTex (s : String) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (Formula.formatString (A.render (.fields A.letters)))

/-- Prints the sentence letters of the sentence `s`, each once, in the order they first come
in, with a space between them, or fails with `s`'s parse error: what the wrapper has Lean
evaluate for the letters that the fields of a format string are for. -/
def letters (s : String) : IO Unit := do
  IO.print (" ".intercalate (← IO.ofExcept (Formula.parse s)).letters)

/-- Prints the systems of the boxes of the sentence `s`, each once, as numbers, in their
order, with a space between them, 0 being the system of the box that is written with none.
Fails with `s`'s parse error. It is what the wrapper has Lean evaluate to box a premise for
each system. -/
def systems (s : String) : IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  IO.print (" ".intercalate ((A.systems.mergeSort (· ≤ ·)).map toString))

end Tableau
