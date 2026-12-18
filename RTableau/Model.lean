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
field that is left out is empty: `{}` is a world where no letter holds, with no world below.

That is a model as it is read with all the `Rules` on. With some off it is read otherwise:
without transitivity, a world sees the worlds just below it and no others; without Löb's rule,
a world can see a world above it, or itself, by its `back`; and unless the rules for
comparisons are all on, with transitivity, the comparisons that hold at a world are those
written among its `letters`, and its `order` says nothing. -/
structure Model where
  /-- The system for which the worlds above see this world: they see it for that one and for no
  other, so `□ₐA` holds at a world if `A` holds at every world below it that is of system `a`.
  The system of the first world doesn't matter. -/
  system : Nat := 0
  /-- The sentence letters that hold at this world. The others don't. Where comparisons are
  not what the orders say, a rule for them being off, the comparisons that hold at this world
  are written here too, as in a sentence, and the others don't hold. -/
  letters : List String := []
  /-- A world that this one sees besides those below it, by how far up it is: 1 for this world
  itself, 2 for the world just above, and so on, and 0 for none. Löb's rule excludes it. -/
  back : Nat := 0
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
        <|> (tok "back" *> tok ":=" *> ({ m with back := · }) <$> (digits <* ws))
        <|> (tok "letters" *> tok ":=" *> ({ m with letters := · }) <$> list string)
        <|> (tok "order" *> tok ":=" *> ({ m with order := · }) <$> list (list string))
        <|> (tok "sees" *> tok ":=" *> ({ m with sees := · }) <$> list world)
        <|> fail "expected system, letters, back, order, sees or }"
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
  let back := if m.back = 0 then [] else [s!"back := {m.back}"]
  match system ++ letters ++ back ++ order ++ sees with
  | [] => "{}"
  | fields => s!"\{ {", ".intercalate fields} }"

/-- The model with one world for those just below a world that are written the same, all the
way down: the same sentences hold in it, since such worlds have the same hold at them. -/
partial def merged (m : Model) : Model :=
  let below := m.sees.map merged
  { m with sees := ((below.map fun w => (w.lean, w)).foldl
      (fun kept (written, w) => if kept.any (·.1 == written) then kept else kept ++ [(written, w)]) []).map (·.2) }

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
  /-- The comparisons that hold here, where they are written and not what the orders say. -/
  compares : List Formula := []
  /-- The place of a world on the way down to this one, or its own, that it sees. -/
  back : Option Nat := none
  /-- The world's order, of boxed formulas. -/
  order : List (List Formula) := []
  deriving Inhabited, BEq

/-- The comparison `c` with the two boxed formulas it compares: an edge of the graph that the
order of the boxed formulas at a world must extend. -/
def edge : Formula → Option (Formula × Formula × Formula)
  | □[a]A ≺ □[b]B => some (□[a]A ≺ □[b]B, □[a]A, □[b]B)
  | □[a]A ≼ □[b]B => some (□[a]A ≼ □[b]B, □[a]A, □[b]B)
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

/-- Comparisons among `es` that go round in a circle: a strict one, `□A ≺ □B`, and others that
lead from `□B` back to `□A`. No order satisfies them. -/
def circle (es : List (Formula × Formula × Formula)) : Option (List Formula) :=
  es.findSome? fun
    | (□[c]C ≺ □[d]D, C', D') => (path es D' C').map ((□[c]C ≺ □[d]D) :: ·)
    | _ => none

/-- A model as it is worked with: its worlds, in their places. -/
abbrev Worlds := Array World

namespace Model

/-- The worlds of the model as they are written, each with its place, where `i` is the place
of the first and `above` the places of the worlds on the way down to it, the nearest first. -/
partial def places (m : Model) (i : Nat := 0) (above : List Nat := []) : List (Model × World) :=
  (m, { above := above.head?, last := i + m.size - 1, system := m.system
        back := if m.back = 0 then none else (i :: above)[m.back - 1]? }) ::
    (m.sees.foldl (fun (found, j) w => (found ++ w.places j (i :: above), j + w.size)) ([], i + 1)).1

/-- The boxed formula that `s` is, written as in a sentence. -/
def boxed (s : String) : Except String Formula :=
  match Formula.parse s with
  | .ok (□[a]A) => pure □[a]A
  | .ok A => throw s!"{A} is not a boxed formula, and an order is of boxed formulas"
  | .error e => throw s!"{s} is not a formula: {e}"

/-- The model's worlds, or what is wrong with it as written: a letter that no sentence has, or
something in an order that is not a boxed formula, or a `back` to further up than there are
worlds. A comparison among the letters is one that holds at the world, and is read as that
where `r` has comparisons written, not `ordered`. What is written is read here, once. -/
def worlds (m : Model) (r : Rules := {}) : Except String Worlds :=
  List.toArray <$> m.places.mapM fun (w, place) => do
    let mut (letters, compares) := ([], [])
    for a in w.letters do
      match Formula.parse a with
      | .ok (.atom _) => letters := letters ++ [a]
      | .ok A =>
        unless (edge A).isSome && !r.ordered do throw s!"{a} is not a sentence letter"
        compares := compares ++ [A]
      | .error _ => throw s!"{a} is not a sentence letter"
    if w.back ≠ 0 && place.back.isNone then throw s!"back := {w.back} is further up than the first world"
    return { place with letters, compares, order := ← w.order.mapM (·.mapM boxed) }

end Model

namespace Worlds

/-- The places of the worlds just below the one at `i`. -/
def sees (ws : Worlds) (i : Nat) : List Nat :=
  (List.range' (i + 1) (ws[i]!.last - i)).filter (ws[·]!.above == some i)

/-- The places of the worlds on the way down to the world at `i`, from the first to it. -/
partial def way (ws : Worlds) (i : Nat) : List Nat :=
  (match ws[i]!.above with | some j => way ws j | none => []) ++ [i]

/-- The model that the worlds are of, as it is written, from the world at `i` down. -/
partial def model (ws : Worlds) (i : Nat := 0) : Model where
  system := ws[i]!.system
  letters := ws[i]!.letters ++ ws[i]!.compares.map toString
  back := match ws[i]!.back with
    | some k => ((ws.way i).reverse.idxOf k) + 1
    | none => 0
  order := ws[i]!.order.map (·.map toString)
  sees := (ws.sees i).map fun j => ws.model j

/-- For each world, in its place, the places of the worlds it sees: those just below it and the
one its `back` is to, and with `transitive` all that those see, and so on. A world that sees
itself is among them. -/
def seen (ws : Worlds) (transitive : Bool := true) : Array (List Nat) :=
  let direct := ws.mapIdx fun i w => ws.sees i ++ w.back.toList
  if !transitive then direct else
  ws.size.repeat (fun seen => seen.map fun js => (js ++ js.flatMap (seen[·]!)).eraseDups) direct

/-- Where `□ₐA` holds, given where `A` does and what each world sees: at the worlds with `A` at
every world they see that is of system `a`. -/
def always (ws : Worlds) (seen : Array (List Nat)) (a : Nat) (holds : Array Bool) : Array Bool :=
  seen.map fun js => js.all fun j => ws[j]!.system != a || holds[j]!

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

/-- Where `A` holds, as the rules `r` have the model read: for each world, in its place,
whether it does. With the rules for comparisons and transitivity, a comparison holds as its two
boxed formulas came to hold on the way down: the first at a world above the one where the
second did, or the second never, or both at one world, whose order then says. Otherwise it
holds where it is written. Worlds that see each other have the same boxed formulas hold, so
one first holds at the highest of them, and its order is the one that says. -/
def truth (ws : Worlds) (A : Formula) (r : Rules := {}) : Array Bool := go (ws.seen r.transitive) A
where
  go (seen : Array (List Nat)) : Formula → Array Bool
    | .atom a => ws.map (·.letters.contains a)
    | ⊥ => ws.map fun _ => false
    | ∼A => (go seen A).map (!·)
    | A ⋏ B => (go seen A).zipWith (· && ·) (go seen B)
    | A ⋎ B => (go seen A).zipWith (· || ·) (go seen B)
    | A 🡒 B => (go seen A).zipWith (!· || ·) (go seen B)
    | A 🡘 B => (go seen A).zipWith (· == ·) (go seen B)
    | □[a]A => always ws seen a (go seen A)
    | ◇[a]A => (always ws seen a ((go seen A).map (!·))).map (!·)
    | □[a]A ≺ □[b]B =>
      if !r.ordered then ws.map (·.compares.contains (□[a]A ≺ □[b]B)) else
      compare (· < ·) □[a]A □[b]B (always ws seen a (go seen A)) (always ws seen b (go seen B))
    | □[a]A ≼ □[b]B =>
      if !r.ordered then ws.map (·.compares.contains (□[a]A ≼ □[b]B)) else
      compare (· ≤ ·) □[a]A □[b]B (always ws seen a (go seen A)) (always ws seen b (go seen B))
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

/-- Whether `A` holds in the model, as the rules `r` have it read: at its first world. -/
def satisfies (ws : Worlds) (A : Formula) (r : Rules := {}) : Bool := (truth ws A r)[0]!

/-- A world as it is spoken of: `w₃`. -/
def called (i : Nat) : String := "w" ++ if i = 0 then "₀" else subscript i

/-- What the model, read as the rules `r` have it, has that a rule excludes, each with the name
of the rule: for each rule, the first such thing there is. A world that sees a world that sees
another, without seeing that one, is excluded by `transitive`; a world with a `back`, by
`loeb`; and where the comparisons are written, one that holds at a world and not at a world
it sees by `persistent`, comparisons at a world that go round in a circle by `acyclic`, and a
comparison of `A`, or one that is written, that fails at a world where its first formula holds
and its converse fails too, by `total`, the converses being looked at as well. A comparison written where its first formula doesn't
hold is excluded by no rule that can be turned off: it is `witnessed`.

What an open branch describes obeys the rules that built it, but a comparison that the branch
asks nothing of is not written, so `total` is looked for only where it is off. With `implied`,
what the rules that are on have follow from what is written counts as holding too, so that a
rule is seen to be broken by what a description leaves unsaid. -/
def violations (ws : Worlds) (A : Formula) (r : Rules := {}) (implied : Bool := false) : List (String × String) :=
  let all := ws.seen r.transitive
  let places := List.range ws.size
  let find {α : Type} (f : Nat → Option α) := places.findSome? f
  let transitive := find fun i => all[i]!.findSome? fun j => all[j]!.findSome? fun k =>
    if all[i]!.contains k then none else
      some s!"{called i} sees {called j}, which sees {called k}, and {called i} doesn't see {called k}"
  let loeb := find fun i => ws[i]!.back.map fun k =>
    if k = i then s!"{called i} sees itself" else s!"{called i} sees {called k}, which is above it"
  let written := if r.ordered then [] else
    let cs := (A.comparisons ++ ws.toList.flatMap (·.compares)).eraseDups
    let cs := (cs ++ cs.map (·.converse)).eraseDups
    let sides := cs.filterMap fun c => (edge c).map fun (_, first, second) => (c, truth ws first r, truth ws second r)
    /- What holds at each world: what is written, and with `implied` what the rules that are on
    have follow from it, a comparison of a formula that holds with one that doesn't, by
    `total`, and what holds at a world that sees this one, by `persistent`. -/
    let held := places.map fun i => ws[i]!.compares ++
      if implied && r.total then sides.filterMap fun (c, first, second) =>
        if first[i]! && !second[i]! then some c else none else []
    let held := places.map fun i => (held[i]! ++
      if implied && r.persistent then (places.filter (all[·]!.contains i)).flatMap (held[·]!) else []).eraseDups
    let persistent := find fun i => held[i]!.findSome? fun c => all[i]!.findSome? fun j =>
      if held[j]!.contains c then none else
        some s!"{c} holds at {called i} and not at {called j}, which {called i} sees"
    let acyclic := find fun i => (circle (held[i]!.filterMap edge)).map fun cs =>
      s!"at {called i}, {", ".intercalate (cs.map toString)} go round in a circle"
    let total := if r.total then none else find fun i => sides.findSome? fun (c, first, _) =>
      if first[i]! && !held[i]!.contains c && !held[i]!.contains c.converse then
        some s!"at {called i}, {(edge c).map (·.2.1) |>.getD c} holds, and neither {c} nor {c.converse} does"
      else none
    let witnessed := find fun i => sides.findSome? fun (c, first, _) =>
      if ws[i]!.compares.contains c && !first[i]! then
        some s!"{c} is written at {called i}, where its first formula doesn't hold" else none
    [("persistent", persistent), ("total", total), ("acyclic", acyclic), ("witnessed", witnessed)]
  ([("transitive", transitive), ("loeb", loeb)] ++ written).filterMap fun (rule, found) => found.map (rule, ·)

/-- What is wrong with the model for the rules `r`, if anything: the first thing it has that
one of them excludes, as `violations` finds it for `A`. A model that a rule excludes shows
nothing of the sentences that fail in it. -/
def wrong (ws : Worlds) (A : Formula) (r : Rules := {}) : Option String :=
  (ws.violations A r).findSome? fun (rule, found) =>
    if (r.off.contains rule) then none else
    some (found ++ if rule == "witnessed" then "" else s!": the rule `{rule}` excludes that")

/-- The boxed formulas in the model's orders, each once, in the order of the worlds. -/
def ordered (ws : Worlds) : List Formula := (ws.toList.flatMap (·.order.flatten)).eraseDups

/-- The model with only what first holds at a world in that world's order. It is the same
model, since nothing else is ordered there, written with what its orders do say: nothing, where
the rules `r` have the comparisons written. -/
def trimmed (ws : Worlds) (r : Rules := {}) : Worlds :=
  if !r.ordered then ws.map ({ · with order := [] }) else
  let firsts := ws.ordered.map fun A => (A, first ws (truth ws A r))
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
  (ws.toList.flatMap fun w => w.letters ++ (w.compares ++ w.order.flatten).flatMap (·.letters)).eraseDups

/-- The world at place `i` and the worlds below it, as a tree of the `forest` LaTeX package, at
depth `d`: a node for each, of two parts, the world and what holds there, with the nodes of the
worlds just below nested in it. What holds is the world's letters, and then its order, with the
name that `name` gives a boxed formula in place of it: `≺` between those witnessed one before
the other, and `≈` between those witnessed together. A world of a system other than 0 has the
number of its system by the arrow to it, and one that sees a world above it, or itself, has
`↺` and that world after what holds. Comparisons that are written are among what holds. -/
partial def tree (s : Formula.Style) (name : Formula → String) (ws : Worlds) (i d : Nat) : String :=
  let w := ws[i]!
  let order := w.order.map fun together => " \\approx ".intercalate (together.map name)
  let back := match w.back with | some k => [s!"\\circlearrowleft w_\{{k}}"] | none => []
  let holds := w.letters.map s.letter ++ w.compares.map (·.render s)
    ++ (if order.isEmpty then [] else [" \\prec ".intercalate order])
  let says := (if holds.isEmpty then "" else s!"$\\Vdash {", ".intercalate holds}$")
    ++ String.join (back.map fun b => s!" ${b}$")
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
def tex (ws : Worlds) (s : Formula.Style := .tex) (r : Rules := {}) : String :=
  let ws := ws.trimmed r
  let ordered := ws.ordered
  let name (A : Formula) := s!"b_\{{ordered.idxOf A + 1}}"
  let key := ordered.map fun A =>
    s!"\n  \\node[anchor=north, inner sep=0pt] at ([yshift=-3mm]current bounding box.south) \{${name A} = {A.render s}$};"
  "\\begin{forest}\n  for tree={rectangle split, rectangle split horizontal, rectangle split parts=2, inner sep=2pt,\n"
    ++ "    anchor=text, parent anchor=one south, child anchor=one north, l=12mm, l sep=0pt, s sep=5mm,\n"
    ++ "    edge={->, >=stealth}}" ++ tree s name ws 0 1 ++ "".intercalate key ++ "\n\\end{forest}\n"

end Worlds

end Tableau
