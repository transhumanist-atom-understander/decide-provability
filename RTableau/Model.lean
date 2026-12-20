import Std.Internal.Parsec
import RTableau.Formula

namespace Tableau

open Notation

/-- A model of R⁻, written as its first world: a finite tree of worlds, read as the transitive
order it generates, with the sentence letters that hold at each and an order for the boxed
formulas that first hold there.

A boxed formula holds at a world if its formula holds at every world below it, so once it holds
it holds at every world further down, and it is witnessed at the world where it first does. The
boxed formulas that hold at a world are witnessed in the order they had at the world above,
followed by those that first hold at this one, in its `order`. `□A ≺ □B` holds at a world if
`□A` holds there and `□B` doesn't, or was witnessed after it, and `□A ≼ □B` if `□A` holds there
and `□B` doesn't, or wasn't witnessed before it.

Every term of this type whose worlds are of one system is a model of R⁻: that is de Jongh's
Lemma 2 (*A simplification of a completeness proof of Guaspari and Solovay*, 1987), with
persistence. With worlds of several systems it is a model of what holds of any systems that
extend arithmetic: each box GL's, a boxed formula that holds, or a comparison, provable in each
system, and the boxed formulas of all the systems in one order. So a sentence that doesn't
hold at the first world of one is not a theorem of R⁻, and no tableau is needed to see it. A
field that is left out is empty: `{}` is a world where no letter holds, with no world below. -/
structure Model where
  /-- The system for which the worlds above see this world: they see it for that one and for no
  other, so `□ₐA` holds at a world if `A` holds at every world below it that is of system `a`.
  The system of the first world doesn't matter. -/
  system : Nat := 0
  /-- The sentence letters that hold at this world. The others don't. -/
  letters : List String := []
  /-- Boxed formulas, written as in a sentence, as they are witnessed if they first hold at
  this world: those of a list together, before those of the next. A boxed formula that first
  holds here and is in none of the lists is witnessed after all that are, together with the
  others in none. One that doesn't first hold here is not ordered here, whatever is written. -/
  order : List (List String) := []
  /-- The worlds just below this one: it sees them, and every world that they see. -/
  sees : List Model := []
  deriving Inhabited

namespace Model

open Std.Internal.Parsec String in
/-- The model that `s` is the Lean term of, as one is written: `{ letters := ["p"], order :=
[["□q"], ["□p", "□r"]], sees := [{ system := 1 }] }`, with the fields it has, in any order. -/
partial def parse (s : String) : Except String Model := (ws *> world <* eof).run s
where
  tok (s : String) : Parser Unit := skipString s <* ws
  /-- `[item, item]`. -/
  list {α : Type} (item : Parser α) : Parser (List α) :=
    tok "[" *> ((tok "]" *> pure []) <|> do
      let first ← item
      let rest ← many (tok "," *> item)
      tok "]"
      pure (first :: rest.toList))
  /-- A string literal, with Lean's escapes. -/
  string : Parser String := skipChar '"' *> manyChars (escaped <|> satisfy (· != '"')) <* tok "\""
  escaped : Parser Char := skipChar '\\' *> do
    match ← any with
    | 'n' => pure '\n' | 't' => pure '\t' | 'r' => pure '\r'
    | 'x' => (Char.ofNat ∘ hex) <$> take 2
    | 'u' => (Char.ofNat ∘ hex) <$> (skipChar '{' *> many1Chars hexDigit <* skipChar '}')
    | c => if "\\\"'".contains c then pure c else fail s!"\\{c} is not an escape"
  hex (digits : String) : Nat :=
    digits.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
  world : Parser Model := tok "{" *> fields {}
  fields (m : Model) : Parser Model :=
    (tok "}" *> pure m) <|> do
      let m ← (tok "system" *> tok ":=" *> ({ m with system := · }) <$> (digits <* ws))
        <|> (tok "letters" *> tok ":=" *> ({ m with letters := · }) <$> list string)
        <|> (tok "order" *> tok ":=" *> ({ m with order := · }) <$> list (list string))
        <|> (tok "sees" *> tok ":=" *> ({ m with sees := · }) <$> list world)
        <|> fail "expected system, letters, order, sees or }"
      (tok "," *> fields m) <|> (tok "}" *> pure m)

/-- The model as a Lean term, as it would be written: each world on a line of its own, at depth
`d`, within the world above, and no field that is empty. -/
partial def lean (m : Model) (d : Nat := 0) : String :=
  let list (items : List String) := s!"[{", ".intercalate items}]"
  let letters := if m.letters.isEmpty then [] else [s!"letters := {list (m.letters.map (·.quote))}"]
  let order := if m.order.isEmpty then [] else
    [s!"order := {list (m.order.map fun together => list (together.map (·.quote)))}"]
  let sees := if m.sees.isEmpty then [] else
    [s!"sees := [{",".intercalate (m.sees.map fun w => s!"\n{"".pushn ' ' (2 * (d + 1))}{w.lean (d + 1)}")} ]"]
  let system := if m.system = 0 then [] else [s!"system := {m.system}"]
  match system ++ letters ++ order ++ sees with
  | [] => "{}"
  | fields => s!"\{ {", ".intercalate fields} }"

/-- The number of worlds. -/
partial def size (m : Model) : Nat := m.sees.foldl (· + ·.size) 1

end Model

/-- A world of a model, as what holds is worked out from. The worlds of a model are counted
from its first, each before the worlds below it and those before the next beside it, and a
world is known by its place in that count. -/
structure World where
  /-- The place of the world just above, if there is one. -/
  above : Option Nat
  /-- The place of the last world below: the worlds below are those after this one, up to it. -/
  last : Nat
  /-- The system for which the worlds above see this one. -/
  system : Nat := 0
  /-- The sentence letters that hold here. -/
  letters : List String := []
  /-- The world's order, of boxed formulas. -/
  order : List (List Formula) := []
  deriving Inhabited, BEq

/-- A model as it is worked with: its worlds, in their places. -/
abbrev Worlds := Array World

namespace Model

/-- The worlds of the model as they are written, each with its place, where `i` is the place
of the first and `above` that of the world just above it. -/
partial def places (m : Model) (i : Nat := 0) (above : Option Nat := none) : List (Model × World) :=
  (m, { above, last := i + m.size - 1, system := m.system }) ::
    (m.sees.foldl (fun (found, j) w => (found ++ w.places j (some i), j + w.size)) ([], i + 1)).1

/-- The boxed formula that `s` is, written as in a sentence. -/
def boxed (s : String) : Except String Formula :=
  match Formula.parse s with
  | .ok (□[a]A) => pure □[a]A
  | .ok A => throw s!"{A} is not a boxed formula, and an order is of boxed formulas"
  | .error e => throw s!"{s} is not a formula: {e}"

/-- The model's worlds, or what is wrong with it as written: a letter that no sentence has, or
something in an order that is not a boxed formula. What is written is read here, once. -/
def worlds (m : Model) : Except String Worlds :=
  List.toArray <$> m.places.mapM fun (w, place) => do
    for a in w.letters do
      unless Formula.parse a matches .ok (.atom _) do throw s!"{a} is not a sentence letter"
    return { place with letters := w.letters, order := ← w.order.mapM (·.mapM boxed) }

end Model

namespace Worlds

/-- The places of the worlds just below the one at `i`. -/
def sees (ws : Worlds) (i : Nat) : List Nat :=
  (List.range' (i + 1) (ws[i]!.last - i)).filter (ws[·]!.above == some i)

/-- The model that the worlds are of, as it is written, from the world at `i` down. -/
partial def model (ws : Worlds) (i : Nat := 0) : Model where
  system := ws[i]!.system
  letters := ws[i]!.letters
  order := ws[i]!.order.map (·.map toString)
  sees := (ws.sees i).map fun j => ws.model j

/-- Where `□ₐA` holds, given where `A` does: at the worlds with `A` at every world below that
is of system `a`. -/
def always (ws : Worlds) (a : Nat) (holds : Array Bool) : Array Bool :=
  ws.mapIdx fun i w => (List.range' (i + 1) (w.last - i)).all fun j => ws[j]!.system != a || holds[j]!

/-- For each world where a boxed formula holds, the place of the world where it first held, on
the way down to it, given where it holds. -/
def first (ws : Worlds) (holds : Array Bool) : Array (Option Nat) := Id.run do
  let mut found := #[]
  for i in [0:ws.size] do
    found := found.push (if holds[i]! then ws[i]!.above.bind (found[·]!) <|> some i else none)
  return found

/-- When the boxed formula `A` is witnessed at a world, among those that first hold there: the
place in the order of the list it is in, or after them all. -/
def _root_.Tableau.World.rank (w : World) (A : Formula) : Nat :=
  (w.order.findIdx? (·.contains A)).getD w.order.length

/-- Where `A` holds: for each world, in its place, whether it does. A comparison holds as its
two boxed formulas came to hold on the way down: the first at a world above the one where the
second did, or the second never, or both at one world, whose order then says. -/
def truth (ws : Worlds) : Formula → Array Bool
  | .atom a => ws.map (·.letters.contains a)
  | ⊥ => ws.map fun _ => false
  | ∼A => (truth ws A).map (!·)
  | A ⋏ B => (truth ws A).zipWith (· && ·) (truth ws B)
  | A ⋎ B => (truth ws A).zipWith (· || ·) (truth ws B)
  | A 🡒 B => (truth ws A).zipWith (!· || ·) (truth ws B)
  | A 🡘 B => (truth ws A).zipWith (· == ·) (truth ws B)
  | □[a]A => always ws a (truth ws A)
  | ◇[a]A => (always ws a ((truth ws A).map (!·))).map (!·)
  | □[a]A ≺ □[b]B => compare (· < ·) □[a]A □[b]B (always ws a (truth ws A)) (always ws b (truth ws B))
  | □[a]A ≼ □[b]B => compare (· ≤ ·) □[a]A □[b]B (always ws a (truth ws A)) (always ws b (truth ws B))
where
  /-- Where the boxed formula `A` is witnessed and `B` is not, or is and `before` says how the
  two were witnessed where they first held together, given where each holds. A world above another
  comes before it, so of two on the way down to a world it has the earlier place. -/
  compare (before : Nat → Nat → Bool) (A B : Formula) (a b : Array Bool) : Array Bool :=
    let (a, b) := (first ws a, first ws b)
    ws.mapIdx fun i _ =>
      match a[i]!, b[i]! with
      | none, _ => false
      | some _, none => true
      | some j, some k => if j = k then before (ws[j]!.rank A) (ws[j]!.rank B) else j < k

/-- Whether `A` holds in the model: at its first world. -/
def satisfies (ws : Worlds) (A : Formula) : Bool := (truth ws A)[0]!

/-- The boxed formulas in the model's orders, each once, in the order of the worlds. -/
def ordered (ws : Worlds) : List Formula := (ws.toList.flatMap (·.order.flatten)).eraseDups

/-- The model with only what first holds at a world in that world's order. It is the same
model, since nothing else is ordered there, written with what its orders do say. -/
def trimmed (ws : Worlds) : Worlds :=
  let firsts := ws.ordered.map fun A => (A, first ws (truth ws A))
  ws.mapIdx fun i w =>
    let here (A : Formula) := (firsts.lookup A).bind (·[i]!) == some i
    { w with order := (w.order.map (·.filter here)).filter (!·.isEmpty) }

/-- The model without the orders that order nothing: those of one list, which only put what is
in it before what is not. -/
def plain (ws : Worlds) : Worlds :=
  ws.map fun w => { w with order := if w.order.length ≤ 1 then [] else w.order }

/-- The sentence letters that the model has, at its worlds and in its orders, each once, in the
order of the worlds. -/
def alphabet (ws : Worlds) : List String :=
  (ws.toList.flatMap fun w => w.letters ++ w.order.flatten.flatMap (·.letters)).eraseDups

/-- The world at place `i` and the worlds below it, as a tree of the `forest` LaTeX package, at
depth `d`: a node for each, of two parts, the world and what holds there, with the nodes of the
worlds just below nested in it. What holds is the world's letters, and then its order, with the
name that `name` gives a boxed formula in place of it: `≺` between those witnessed one before
the other, and `≈` between those witnessed together. A world of a system other than 0 has the
number of its system by the arrow to it. -/
partial def tree (s : Formula.Style) (name : Formula → String) (ws : Worlds) (i d : Nat) : String :=
  let w := ws[i]!
  let order := w.order.map fun together => " \\approx ".intercalate (together.map name)
  let holds := w.letters.map s.letter ++ (if order.isEmpty then [] else [" \\prec ".intercalate order])
  let says := if holds.isEmpty then "" else s!"$\\Vdash {", ".intercalate holds}$"
  let system := if w.system = 0 then "" else
    s!", edge label=\{node[midway, right, inner sep=2pt, font=\\scriptsize]\{${w.system}$}}"
  s!"\n{"".pushn ' ' (2 * d)}[\{$w_\{{i}}$\\nodepart\{two}{says}}{system}{"".intercalate ((ws.sees i).map (tree s name ws · (d + 1)))}]"

/-- The model as a tree of the `forest` LaTeX package, which also needs `amssymb` and the TikZ
library `shapes.multipart`, in the LaTeX style `s`: an arrow from each world to the worlds just
below it, the others that it sees being those further down, and by each world the letters that
hold there and the order of the boxed formulas that first hold there, as `trimmed` has it. The
boxed formulas are long, so they are named `b₁`, `b₂` and so on where the worlds are, and
spelled out below them. A world is midway above the first and last of the worlds just below it,
which are side by side, and `forest` puts them as far apart as what is drawn below each and
written to its right takes: it has the sizes of what is typeset, which are not to be had here. -/
def tex (ws : Worlds) (s : Formula.Style := .tex) : String :=
  let ws := ws.trimmed
  let ordered := ws.ordered
  let name (A : Formula) := s!"b_\{{ordered.idxOf A + 1}}"
  let key := ordered.map fun A =>
    s!"\n  \\node[anchor=north, inner sep=0pt] at ([yshift=-3mm]current bounding box.south) \{${name A} = {A.render s}$};"
  "\\begin{forest}\n  for tree={rectangle split, rectangle split horizontal, rectangle split parts=2, inner sep=2pt,\n"
    ++ "    anchor=text, parent anchor=one south, child anchor=one north, l=12mm, l sep=0pt, s sep=5mm,\n"
    ++ "    edge={->, >=stealth}}" ++ tree s name ws 0 1 ++ "".intercalate key ++ "\n\\end{forest}\n"

/-- The models that `m` is with one thing less: a world just below its first, with all below
that one, a letter of its first world, or that world's order; or a world below with one thing
less. -/
partial def _root_.Tableau.Model.less (m : Model) : List Model :=
  (List.range m.sees.length).map (fun k => { m with sees := m.sees.eraseIdx k })
    ++ m.letters.map (fun a => { m with letters := m.letters.erase a })
    ++ (if m.order.isEmpty then [] else [{ m with order := [] }])
    ++ (List.range m.sees.length).flatMap fun k => m.sees[k]!.less.map fun w => { m with sees := m.sees.set k w }

/-- `m`, at whose first world `A` fails, with things taken from it one at a time for as long as
`A` still fails there: a countermodel no world, letter or order of which can be done without. -/
partial def _root_.Tableau.Model.shrunk (m : Model) (A : Formula) : Model :=
  match m.less.find? fun n => match n.worlds with | .ok ws => !satisfies ws A | .error _ => false with
  | some n => n.shrunk A
  | none => m

end Worlds

end Tableau
