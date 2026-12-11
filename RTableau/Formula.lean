import Std.Internal.Parsec

namespace Tableau

/-- A formula of Guaspari and Solovay's R⁻: GL's, with every connective Priest's tableau rules
speak about, and the witness comparisons of two boxed formulas. -/
inductive Formula
  | atom (name : String)
  | bot
  | neg (A : Formula)
  | and (A B : Formula)
  | or (A B : Formula)
  | imp (A B : Formula)
  | iff (A B : Formula)
  | box (A : Formula)
  | dia (A : Formula)
  /-- `□A ≺ □B`: `□A` is witnessed before `□B` is. -/
  | prec (A B : Formula)
  /-- `□A ≼ □B`: `□A` is witnessed, and `□B` is not witnessed before it. -/
  | preceq (A B : Formula)
  deriving DecidableEq, Ord, Hashable

instance : Coe String Formula := ⟨.atom⟩

-- Symbols for the connectives, for the tableau's own code: the `.lean` files of tableaux name
-- the constructors instead. The witness comparisons are written with the boxes of the formulas
-- they compare.
namespace Notation
scoped notation:max "⊥" => Formula.bot
scoped prefix:max "∼" => Formula.neg
scoped infixr:35 " ⋏ " => Formula.and
scoped infixr:30 " ⋎ " => Formula.or
scoped infixr:25 " 🡒 " => Formula.imp
scoped infix:20 " 🡘 " => Formula.iff
scoped prefix:max "□" => Formula.box
scoped prefix:max "◇" => Formula.dia
scoped notation:40 "□" A:max " ≺ " "□" B:max => Formula.prec A B
scoped notation:40 "□" A:max " ≼ " "□" B:max => Formula.preceq A B
end Notation

open Notation

namespace Formula

open Std.Internal.Parsec String in
/-- A sentence letter is any run of characters other than whitespace, parentheses and the
connectives; `¬ □ ◇ ⊡` bind tightest, then `≺` and `≼`, so that what they compare must be
written as boxed formulas, then `∧`, `∨`, `→`, `↔`, each associating to the right; `⊤` is `¬⊥`
and `⊡A` is `A ∧ □A`. -/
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
    (tok "≺" *> compare prec a) <|> (tok "≼" *> compare preceq a) <|> pure a
  /-- `a` compared, by `op`, with the formula that comes next. -/
  compare (op : Formula → Formula → Formula) (a : Formula) : Parser Formula := do
    match a, ← unary with
    | □A, □B => pure (op A B)
    | _, _ => fail "≺ and ≼ compare boxed formulas"
  unary : Parser Formula :=
    (tok "¬" *> neg <$> unary) <|> (tok "□" *> box <$> unary) <|> (tok "◇" *> dia <$> unary)
    <|> (tok "⊡" *> (fun A => A ⋏ □A) <$> unary)
    <|> (tok "⊥" *> pure ⊥) <|> (tok "⊤" *> pure ∼⊥)
    <|> (tok "(" *> formula <* tok ")")
    <|> atom <$> (many1Chars (satisfy fun c => !c.isWhitespace && !"()¬□◇⊡⊥⊤∧∨→↔≺≼".contains c) <* ws)
  tok (s : String) : Parser Unit := skipString s <* ws

/-- How to spell the connectives, and a sentence letter: as it is. -/
structure Style where
  (neg box dia bot and or imp iff prec preceq : String)
  letter : String → String := id

def Style.unicode : Style :=
  { neg := "¬", box := "□", dia := "◇", bot := "⊥", and := " ∧ ", or := " ∨ ", imp := " → ", iff := " ↔ ",
    prec := " ≺ ", preceq := " ≼ " }

def Style.tex : Style :=
  { neg := "\\lnot ", box := "\\Box ", dia := "\\Diamond ", bot := "\\bot",
    and := " \\land ", or := " \\lor ", imp := " \\to ", iff := " \\leftrightarrow ",
    prec := " \\prec ", preceq := " \\preccurlyeq " }

/-- `A` in style `s`, with parentheses around any operand that has a binary connective. -/
def render (s : Style) : Formula → String
  | atom a => s.letter a
  | ⊥ => s.bot
  | ∼A => s.neg ++ operand A (render s A)
  | □A => s.box ++ operand A (render s A)
  | ◇A => s.dia ++ operand A (render s A)
  | A ⋏ B => operand A (render s A) ++ s.and ++ operand B (render s B)
  | A ⋎ B => operand A (render s A) ++ s.or ++ operand B (render s B)
  | A 🡒 B => operand A (render s A) ++ s.imp ++ operand B (render s B)
  | A 🡘 B => operand A (render s A) ++ s.iff ++ operand B (render s B)
  | □A ≺ □B => s.box ++ operand A (render s A) ++ s.prec ++ s.box ++ operand B (render s B)
  | □A ≼ □B => s.box ++ operand A (render s A) ++ s.preceq ++ s.box ++ operand B (render s B)
where
  /-- The operand `A`, rendered as `r`, parenthesized if it has a binary connective. -/
  operand : Formula → String → String
    | atom _, r | ⊥, r | ∼_, r | □_, r | ◇_, r => r
    | _, r => s!"({r})"

instance : ToString Formula := ⟨render .unicode⟩

/-- `A` as a Lean term naming the constructors, as in the `.lean` file of a tableau. -/
protected def repr : Formula → String
  | atom a => a.quote
  | ⊥ => ".bot"
  | ∼A => s!"(.neg {A.repr})"
  | □A => s!"(.box {A.repr})"
  | ◇A => s!"(.dia {A.repr})"
  | A ⋏ B => s!"(.and {A.repr} {B.repr})"
  | A ⋎ B => s!"(.or {A.repr} {B.repr})"
  | A 🡒 B => s!"(.imp {A.repr} {B.repr})"
  | A 🡘 B => s!"(.iff {A.repr} {B.repr})"
  | □A ≺ □B => s!"(.prec {A.repr} {B.repr})"
  | □A ≼ □B => s!"(.preceq {A.repr} {B.repr})"

instance : Repr Formula := ⟨fun A _ => A.repr⟩

/-- The sentence letters of `A`, each once, in the order they first come in. -/
def letters (A : Formula) : List String := (all A).eraseDups
where
  all : Formula → List String
    | atom a => [a]
    | ⊥ => []
    | ∼A | □A | ◇A => all A
    | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B | □A ≺ □B | □A ≼ □B => all A ++ all B

/-- The LaTeX style for a Python format string: in place of a sentence letter, its place among
`letters`, between marks that `formatString` makes the braces of a replacement field. Python can then
put in each letter as it would have it in LaTeX, which is not for Lean to know. -/
def Style.fields (letters : List String) : Style :=
  { Style.tex with letter := fun a => s!"\uE000{letters.idxOf a}\uE001" }

/-- `tex`, which is in the style `Style.fields`, as a Python format string: its braces are
doubled, to stand for themselves, and the marks around the place of a letter are braces. -/
def formatString (tex : String) : String :=
  tex.foldl (fun s c => match c with
    | '{' => s ++ "{{" | '}' => s ++ "}}" | '\uE000' => s.push '{' | '\uE001' => s.push '}'
    | c => s.push c) ""

/-- Whether `A` is a formula of GL: it has no witness comparison. -/
def isGL : Formula → Bool
  | atom _ | ⊥ => true
  | ∼A | □A | ◇A => A.isGL
  | A ⋏ B | A ⋎ B | A 🡒 B | A 🡘 B => A.isGL && B.isGL
  | □_ ≺ □_ | □_ ≼ □_ => false

end Formula

/-- `s` as `String.quote` gives it, a string literal on one line, which is how the wrapper has
what is long printed. A character that is written as it is is put there as a character, not as
the string of it that `String.quote` makes of each, and that is most of them: of a large
tableau, this takes a fifth of the time, which there is more than the tableau takes. -/
def quote (s : String) : String :=
  (s.foldl (fun quoted c =>
    if c.toNat ≤ 31 || c = '"' || c = '\\' || c = '\x7f' then quoted ++ c.quoteCore (inString := true)
    else quoted.push c) "\"").push '"'

end Tableau
