import Std.Internal.Parsec

namespace Tableau

/-- A formula of Guaspari and Solovay's R⁻, with a box for each of several systems: GL's, with
every connective Priest's tableau rules speak about, and the witness comparisons of two boxed
formulas. A system is a number, and a box has the number of the system whose provability it is:
0 for the box that is written with none. -/
inductive Formula
  | atom (name : String)
  | bot
  | neg (A : Formula)
  | and (A B : Formula)
  | or (A B : Formula)
  | imp (A B : Formula)
  | iff (A B : Formula)
  /-- `□ₐA`: `A` is provable in the system `a`. -/
  | box (a : Nat) (A : Formula)
  | dia (a : Nat) (A : Formula)
  /-- `□ₐA ≺ □ᵦB`: `□ₐA` is witnessed before `□ᵦB` is. -/
  | prec (a : Nat) (A : Formula) (b : Nat) (B : Formula)
  /-- `□ₐA ≼ □ᵦB`: `□ₐA` is witnessed, and `□ᵦB` is not witnessed before it. -/
  | preceq (a : Nat) (A : Formula) (b : Nat) (B : Formula)
  deriving DecidableEq, Ord, Hashable

instance : Coe String Formula := ⟨.atom⟩

-- Symbols for the connectives, for the tableau's own code: the `.lean` files of tableaux name
-- the constructors instead. The witness comparisons are written with the boxes of the formulas
-- they compare. A box is written with its system: `□[a]A`.
namespace Notation
scoped notation:max "⊥" => Formula.bot
scoped prefix:max "∼" => Formula.neg
scoped infixr:35 " ⋏ " => Formula.and
scoped infixr:30 " ⋎ " => Formula.or
scoped infixr:25 " 🡒 " => Formula.imp
scoped infix:20 " 🡘 " => Formula.iff
scoped notation:max "□[" a "]" A:max => Formula.box a A
scoped notation:max "◇[" a "]" A:max => Formula.dia a A
scoped notation:40 "□[" a "]" A:max " ≺ " "□[" b "]" B:max => Formula.prec a A b B
scoped notation:40 "□[" a "]" A:max " ≼ " "□[" b "]" B:max => Formula.preceq a A b B
end Notation

open Notation

/-- The number `a` in subscript digits, as a system is written after a box, or nothing for 0,
the system of the box that is written with none. -/
def subscript (a : Nat) : String :=
  if a = 0 then "" else String.ofList ((toString a).toList.map fun c => Char.ofNat (c.toNat - 48 + 0x2080))

namespace Formula

open Std.Internal.Parsec String in
/-- A sentence letter is any run of characters other than whitespace, parentheses and the
connectives; `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`, so that what they compare must be
written as boxed formulas, then `∧`, `∨`, `→`, `↔`, each associating to the right; `⊤` is `¬⊥`
and `⊡A` is `A ∧ □A`. Subscript digits straight after `□`, `◇` or `⊡` are the number of its
system, and those straight after `≺` or `≼` are the system of the two boxes it compares, where
they are written with none: `□p ≺₁ □q` is `□₁p ≺ □₁q`. -/
partial def parse (s : String) : Except String Formula := (ws *> formula <* eof).run s
where
  formula : Parser Formula := binary [("↔", iff), ("→", imp), ("∨", or), ("∧", and)]
  /-- Formulas whose binary connectives are from `ops`, loosest first. -/
  binary : List (String × (Formula → Formula → Formula)) → Parser Formula
    | [] => comparison
    | ops@((sym, op) :: rest) => do
      let A ← binary rest
      (do tok sym; pure (op A (← binary ops))) <|> pure A
  comparison : Parser Formula := do
    let a ← unary
    (do compare prec (← of "≺") a) <|> (do compare preceq (← of "≼") a) <|> pure a
  /-- `a` compared, by `op`, with the formula that comes next, where `k` is the system that
  `op` was written with, if it was written with one: the two boxes are then of that system,
  written with it or with none. -/
  compare (op : Nat → Formula → Nat → Formula → Formula) (k : Option Nat) (a : Formula) :
      Parser Formula := do
    match a, ← unary, k with
    | □[i]A, □[j]B, none => pure (op i A j B)
    | □[i]A, □[j]B, some k =>
      if (i = 0 || i = k) && (j = 0 || j = k) then pure (op k A k B)
      else fail s!"a comparison of system {k} compares boxed formulas of system {k}"
    | _, _, _ => fail "≺ and ≼ compare boxed formulas"
  unary : Parser Formula :=
    (tok "¬" *> neg <$> unary) <|> (do box ((← of "□").getD 0) <$> unary)
    <|> (do dia ((← of "◇").getD 0) <$> unary)
    <|> (do let a := (← of "⊡").getD 0; (fun A => A ⋏ □[a]A) <$> unary)
    <|> (tok "⊥" *> pure ⊥) <|> (tok "⊤" *> pure ∼⊥)
    <|> (tok "(" *> formula <* tok ")")
    <|> atom <$> (many1Chars (satisfy fun c => !c.isWhitespace && !"()¬□◇⊡⊥⊤∧∨→↔≺≼".contains c) <* ws)
  tok (s : String) : Parser Unit := skipString s <* ws
  /-- The symbol `s`, and the system it is written with, in subscript digits, if any. -/
  of (s : String) : Parser (Option Nat) := do
    skipString s
    let digits ← many (satisfy fun c => 0x2080 ≤ c.toNat && c.toNat ≤ 0x2089)
    ws
    pure (if digits.isEmpty then none else some (digits.foldl (fun n c => 10 * n + (c.toNat - 0x2080)) 0))

/-- How to spell the connectives, the box and the diamond of a system, what says that one world
sees another for a system, and a sentence letter: as it is. -/
structure Style where
  (neg bot and or imp iff prec preceq : String)
  (box dia sees : Nat → String)
  letter : String → String := id

def Style.unicode : Style :=
  { neg := "¬", bot := "⊥", and := " ∧ ", or := " ∨ ", imp := " → ", iff := " ↔ ",
    box := ("□" ++ subscript ·), dia := ("◇" ++ subscript ·), sees := ("r" ++ subscript ·),
    prec := " ≺ ", preceq := " ≼ " }

def Style.tex : Style :=
  { neg := "\\lnot ", bot := "\\bot",
    box := fun a => if a = 0 then "\\Box " else s!"\\Box_\{{a}}",
    dia := fun a => if a = 0 then "\\Diamond " else s!"\\Diamond_\{{a}}",
    sees := fun a => if a = 0 then "r" else s!"r_\{{a}}",
    and := " \\land ", or := " \\lor ", imp := " \\to ", iff := " \\leftrightarrow ",
    prec := " \\prec ", preceq := " \\preccurlyeq " }

/-- `A` in style `s`, with parentheses around any operand that has a binary connective. -/
def render (s : Style) : Formula → String
  | atom a => s.letter a
  | ⊥ => s.bot
  | ∼A => s.neg ++ operand A (render s A)
  | □[a]A => s.box a ++ operand A (render s A)
  | ◇[a]A => s.dia a ++ operand A (render s A)
  | A ⋏ B => operand A (render s A) ++ s.and ++ operand B (render s B)
  | A ⋎ B => operand A (render s A) ++ s.or ++ operand B (render s B)
  | A 🡒 B => operand A (render s A) ++ s.imp ++ operand B (render s B)
  | A 🡘 B => operand A (render s A) ++ s.iff ++ operand B (render s B)
  | □[a]A ≺ □[b]B => s.box a ++ operand A (render s A) ++ s.prec ++ s.box b ++ operand B (render s B)
  | □[a]A ≼ □[b]B => s.box a ++ operand A (render s A) ++ s.preceq ++ s.box b ++ operand B (render s B)
where
  /-- The operand `A`, rendered as `r`, parenthesized if it has a binary connective. -/
  operand : Formula → String → String
    | atom _, r | ⊥, r | ∼_, r | □[_]_, r | ◇[_]_, r => r
    | _, r => s!"({r})"

instance : ToString Formula := ⟨render .unicode⟩

/-- `A` as a Lean term naming the constructors, as in the `.lean` file of a tableau. -/
protected def repr : Formula → String
  | atom a => a.quote
  | ⊥ => ".bot"
  | ∼A => s!"(.neg {A.repr})"
  | □[a]A => s!"(.box {a} {A.repr})"
  | ◇[a]A => s!"(.dia {a} {A.repr})"
  | A ⋏ B => s!"(.and {A.repr} {B.repr})"
  | A ⋎ B => s!"(.or {A.repr} {B.repr})"
  | A 🡒 B => s!"(.imp {A.repr} {B.repr})"
  | A 🡘 B => s!"(.iff {A.repr} {B.repr})"
  | □[a]A ≺ □[b]B => s!"(.prec {a} {A.repr} {b} {B.repr})"
  | □[a]A ≼ □[b]B => s!"(.preceq {a} {A.repr} {b} {B.repr})"

instance : Repr Formula := ⟨fun A _ => A.repr⟩

/-- The sentence letters of `A`, each once, in the order they first come in. -/
def letters (A : Formula) : List String := (all A).eraseDups
where
  all : Formula → List String
    | atom a => [a]
    | ⊥ => []
    | ∼A | □[_]A | ◇[_]A => all A
    | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B | □[_]A ≺ □[_]B | □[_]A ≼ □[_]B => all A ++ all B

/-- The LaTeX style with the sentence letters as `latex` has them, and as they are where it has
none: what LaTeX has for `φ` is not for this library to know, and whoever asks says. -/
def Style.texWith (latex : String → Option String) : Style :=
  { Style.tex with letter := fun a => (latex a).getD a }

/-- Whether `A` has no witness comparison: it is a formula of GL, if its boxes are all of one
system. -/
def isGL : Formula → Bool
  | atom _ | ⊥ => true
  | ∼A | □[_]A | ◇[_]A => A.isGL
  | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => A.isGL && B.isGL
  | □[_]_ ≺ □[_]_ | □[_]_ ≼ □[_]_ => false

/-- The systems of `A`'s boxes, each once, from the least number, 0 being the system of the box
that is written with none. -/
def systems (A : Formula) : List Nat := (all A).eraseDups.mergeSort
where
  all : Formula → List Nat
    | atom _ | ⊥ => []
    | ∼A => all A
    | □[a]A | ◇[a]A => a :: all A
    | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => all A ++ all B
    | □[a]A ≺ □[b]B | □[a]A ≼ □[b]B => a :: all A ++ b :: all B

/-- The comparisons in `A`, each once, in the order they first come in, those within a
comparison after it. -/
def comparisons (A : Formula) : List Formula := (all A).eraseDups
where
  all : Formula → List Formula
    | atom _ | ⊥ => []
    | ∼A | □[_]A | ◇[_]A => all A
    | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => all A ++ all B
    | □[a]A ≺ □[b]B => (□[a]A ≺ □[b]B) :: all A ++ all B
    | □[a]A ≼ □[b]B => (□[a]A ≼ □[b]B) :: all A ++ all B

/-- The converse of a comparison, which holds if the comparison fails and its first formula
holds: `□B ≼ □A` of `□A ≺ □B`, and `□B ≺ □A` of `□A ≼ □B`. -/
def converse : Formula → Formula
  | □[a]A ≺ □[b]B => □[b]B ≼ □[a]A
  | □[a]A ≼ □[b]B => □[b]B ≺ □[a]A
  | A => A

/-- How deep the boxes of `A` are within one another, a comparison being as deep as the boxed
formulas it compares. -/
def depth : Formula → Nat
  | atom _ | ⊥ => 0
  | ∼A => A.depth
  | □[_]A | ◇[_]A => A.depth + 1
  | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => max A.depth B.depth
  | □[_]A ≺ □[_]B | □[_]A ≼ □[_]B => max A.depth B.depth + 1

/-- The conditional from `premises` to `conclusion`, with the premises taken to be true and
provable: their conjunction, and its box for each system that the premises and the conclusion
have boxes of, or for the system of the box written with none if they have no box. With no
premises it is `conclusion`. What is provable is provably provable only by transitivity, so
without it, `transitive` false, the conjunction is boxed again and again, by each system, as
deep as the boxes of the premises and the conclusion are: no tableau has a world further down
than that. -/
def argument (premises : List Formula) (conclusion : Formula) (transitive : Bool := true) : Formula :=
  let conj (As : List Formula) := As.dropLast.foldr (· ⋏ ·) (As.getLastD ∼⊥)
  match premises with
  | [] => conclusion
  | _ =>
    let given := conj premises
    let systems := match (given ⋏ conclusion).systems with | [] => [0] | systems => systems
    let deeper (boxed : List Formula) := systems.flatMap fun a => boxed.map (□[a]·)
    let levels := if transitive then 1 else (given ⋏ conclusion).depth
    let boxed := (List.range levels).foldl (fun (all, last) _ => (all ++ deeper last, deeper last)) ([], [given])
    conj (given :: boxed.1) 🡒 conclusion

end Formula

/-- The rules that are on. With all of them, as they are unless turned off, the tableaux are
those of R⁻, and of GL for a sentence with no comparison. Each can be turned off, for the
tableaux of a weaker logic, whose open branches describe what that rule is there to exclude. -/
structure Rules where
  /-- Axiom 4, `□A → □□A`: a world sees what the worlds it sees see. -/
  transitive : Bool := true
  /-- Löb's rule: the world that `¬□A` starts has `□A`, so no world sees itself. Without it,
  and with transitivity, a world can see itself, or a world above it. -/
  loeb : Bool := true
  /-- A comparison that holds is provable: it holds at every world that is seen. -/
  persistent : Bool := true
  /-- A comparison that fails, with its first formula holding, has its converse hold: of two
  boxed formulas, one of which holds, one is witnessed first, or they are witnessed together. -/
  total : Bool := true
  /-- Comparisons at a world don't go round in a circle through a strict one: two boxed
  formulas are not each witnessed before the other. -/
  acyclic : Bool := true
  deriving BEq, Inhabited

namespace Rules

/-- Whether comparisons are what the orders of a model's worlds say: they are with all the
rules for them, and transitivity, which is what has a boxed formula first hold at one world on
the way down. Otherwise a model has the comparisons that hold at each world written there. -/
def ordered (r : Rules) : Bool := r.transitive && r.persistent && r.total && r.acyclic

/-- Whether a comparison is traced back to where it started, by the rule that follows from the
three for comparisons together. -/
def traced (r : Rules) : Bool := r.persistent && r.total && r.acyclic

/-- Whether a world can see itself or a world above it: with transitivity and without Löb's
rule, where a tableau would otherwise go on down for ever. -/
def loops (r : Rules) : Bool := r.transitive && !r.loeb

/-- The rules by name, as they are asked for, and whether each is on. -/
def named (r : Rules) : List (String × Bool) :=
  [("transitive", r.transitive), ("loeb", r.loeb), ("persistent", r.persistent), ("total", r.total),
   ("acyclic", r.acyclic)]

/-- The names of the rules that are off. -/
def off (r : Rules) : List String := r.named.filterMap fun (name, on) => if on then none else some name

end Rules

end Tableau
