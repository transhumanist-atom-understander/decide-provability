import Std.Data.HashMap
import RTableau.Model
import RTableau.Deadline

/-! A model of a sentence on a given frame: the tree of worlds is given, and what is looked for
is the letters that hold at each world and the order of each, with which the sentence holds at
the first world. Something may be given of a world besides: sentences that are to hold there,
and an order for some of its boxed formulas.

The sentence is made to hold there, a formula at a time, as a tableau would have it, but with
no world to add: `□A` holds at a world if `A` is made to hold at each world below it, and fails
if `A` is made to fail at one of them, each of which is tried. A comparison holds as its two
boxed formulas come to hold on the way down, so each pair of worlds on the way is tried for
where they first do, and if that is one world, its order is asked to have them as the
comparison says. What all this comes down to is letters that hold or don't at a world, and
boxed formulas witnessed before others, or no later, at a world: a letter can't both hold and
not, and what is asked of an order can't go round in a circle through a `before`. So the search
is the whole of it: it finds a model if the frame has one, and has none if it doesn't. -/

namespace Tableau

open Notation

namespace Model

/-- What a search has made hold so far. -/
structure Search where
  /-- The formulas made to hold at a world, or not to, by the world's place: the letters among
  them are the model's, and the rest are kept so that a formula is not worked out twice, and
  so that one that is to hold where it was made not to fails at once. -/
  made : Std.HashMap (Nat × Formula) Bool := {}
  /-- What is asked of each world's order, by the world's place, of two boxed formulas `A` and
  `B`: `(A, B, true)` that `A` is witnessed before `B`, and `(A, B, false)` that it is
  witnessed no later. -/
  asked : Array (List (Formula × Formula × Bool))

/-- Whether what is asked has `A` witnessed no later than `B`, by itself or by way of other
formulas: `B` is reached from `A`, each step being something that is asked. -/
def reaches (asked : List (Formula × Formula × Bool)) (A B : Formula) : Bool :=
  go (asked.length + 2) [A] []
where
  go : Nat → List Formula → List Formula → Bool
    | 0, _, _ | _, [], _ => false
    | n + 1, X :: rest, seen =>
      X == B || if seen.contains X then go n rest seen else
        go n (rest ++ asked.filterMap fun (P, Q, _) => if P == X then some Q else none) (X :: seen)

/-- Whether an order can be as asked: none of its formulas is to be witnessed before one that
is to be witnessed no later than it. -/
def possible (asked : List (Formula × Formula × Bool)) : Bool :=
  asked.all fun (A, B, before) => !before || !reaches asked B A

/-- The places of the worlds on the way down to the world at `i`, from the first to it. -/
partial def way (ws : Array World) (i : Nat) : List Nat :=
  (match ws[i]!.above with | some j => way ws j | none => []) ++ [i]

/-- Makes `A` hold at the world at `i`, if `holds`, or not hold there, and goes on with `next`:
the first way of doing so that `next` then finds a model by, if there is one. The ways that
are tried of making a formula hold, or not, are such that no two can both be: where it is `B`
or `C` that is to hold, `B` is, or `B` is not and `C` is; where `□B` is not to hold, `B` fails
at a world below and holds at those before it. So nothing is tried twice. It has nothing if
the deadline has passed, and `within`, which set it, fails then. -/
partial def make (ws : Array World) (A : Formula) (i : Nat) (holds : Bool) (s : Search)
    (next : Search → Option Search) : Option Search :=
  let make := make ws
  if late () then none else
  match s.made[(i, A)]? with
  | some held => if held == holds then next s else none
  | none =>
    let s := { s with made := s.made.insert (i, A) holds }
    /- The worlds below that are of system `a`: those that `□ₐ` is about. -/
    let below (a : Nat) := (List.range' (i + 1) (ws[i]!.last - i)).filter (ws[·]!.system == a)
    /- The boxed formula `B` first holds at the world at `j`: it holds there, and not at the
    world above. -/
    let first (B : Formula) (j : Nat) (s : Search) (next : Search → Option Search) :=
      make B j true s fun s =>
        match ws[j]!.above with
        | some k => make B k false s next
        | none => next s
    /- Of the boxed formulas `B` and `C`: `B` is witnessed here and `C` is not, or both first
    held on the way down, `B` at a world above the one where `C` did, or at the same world,
    whose order is asked to have `B` before `C`, or no later. -/
    let compare (B C : Formula) (before : Bool) :=
      (make B i true s fun s => make C i false s next) <|>
      (way ws i).reverse.findSome? fun k => (way ws i).reverse.findSome? fun j =>
        if k < j then none else
        first B j s fun s => first C k s fun s =>
          if j < k then next s else
          let asked := (B, C, before) :: s.asked[j]!
          if possible asked then next { s with asked := s.asked.set! j asked } else none
    match A, holds with
    | .atom _, _ => next s
    | ⊥, true => none
    | ⊥, false => next s
    | ∼B, _ => make B i (!holds) s next
    -- what is to hold below is made to first: a world's letters are then there to be met
    | B ⋏ □[c]C, true => make □[c]C i true s fun s => make B i true s next
    | B ⋏ C, true => make B i true s fun s => make C i true s next
    | B ⋏ C, false => make B i false s next <|> make B i true s fun s => make C i false s next
    | B ⋎ C, true => make B i true s next <|> make B i false s fun s => make C i true s next
    | B ⋎ C, false => make B i false s fun s => make C i false s next
    | B 🡒 C, true => make B i false s next <|> make B i true s fun s => make C i true s next
    | B 🡒 C, false => make B i true s fun s => make C i false s next
    | B 🡘 C, _ =>
      (make B i true s fun s => make C i holds s next) <|>
      (make B i false s fun s => make C i (!holds) s next)
    | □[b]B, true => ((below b).foldl (fun next j s => make B j true s next) next) s
    | □[b]B, false => (below b).findSome? fun j =>
      (((below b).takeWhile (· != j)).foldl (fun next k s => make B k true s next)
        fun s => make B j false s next) s
    | ◇[b]B, _ => make □[b]∼B i (!holds) s next
    | □[b]B ≺ □[c]C, true => compare □[b]B □[c]C true
    | □[b]B ≼ □[c]C, true => compare □[b]B □[c]C false
    -- a comparison fails if its first formula is not witnessed, or is and the converse holds
    | □[b]B ≺ □[c]C, false =>
      make □[b]B i false s next <|> make □[b]B i true s fun s => make (□[c]C ≼ □[b]B) i true s next
    | □[b]B ≼ □[c]C, false =>
      make □[b]B i false s next <|> make □[b]B i true s fun s => make (□[c]C ≺ □[b]B) i true s next

/-- An order that is as asked: the boxed formulas that are asked about, those that are each to be no
later than the other together, and a list before another if one of its formulas is to be
before, or no later than, one of the other's. The formulas are in the order they were asked
about in. -/
def arranged (asked : List (Formula × Formula × Bool)) : List (List Formula) :=
  let all := (asked.reverse.flatMap fun (A, B, _) => [A, B]).eraseDups
  let together := all.foldl (fun lists A =>
    if lists.any (·.contains A) then lists else
    lists ++ [all.filter fun B => reaches asked A B && reaches asked B A]) []
  go together.length together []
where
  /-- Takes, each time, a list that no formula of another list left is to be before. -/
  go : Nat → List (List Formula) → List (List Formula) → List (List Formula)
    | 0, _, done | _, [], done => done
    | n + 1, left, done =>
      match left.find? fun l => left.all fun m => m == l || !m.any fun X => l.any (reaches asked X ·) with
      | some l => go n (left.filter (· != l)) (done ++ [l])
      | none => done

/-- The frame `m`, whose first world is at `i`, with the letters and orders of a search: of
`letters`, those that the search made hold at a world, in the order they are given in. -/
partial def filled (s : Search) (letters : List String) (m : Model) (i : Nat := 0) : Model :=
  { system := m.system
    letters := letters.filter fun a => s.made[(i, Formula.atom a)]? == some true
    order := (arranged s.asked[i]!).map (·.map toString)
    sees := (m.seesAt i).map fun (w, j) => filled s letters w j }

/-- What the worlds of `m` are given to be, where `i` is the place of the first: for each world,
its place and the sentences written for its letters, each of which is to hold there, as `p`
and `¬p` say of a letter that it holds there or doesn't; and what is asked of its order by the
one written for it, of the formulas in its lists: those of a list no later than each other, and
before those of the next. Fails with what is written that is not a sentence, or not a boxed
formula. -/
partial def given (m : Model) (i : Nat := 0) :
    Except String (List (Nat × List Formula × List (Formula × Formula × Bool))) := do
  let hold ← m.letters.mapM fun a =>
    (Formula.parse a).mapError fun e => s!"{a} is not a sentence: {e}"
  let order ← m.order.mapM (·.mapM fun s => (fun (a, A) => □[a]A) <$> boxed s)
  let together := order.flatMap fun l => l.flatMap fun A => l.filterMap fun B =>
    if A == B then none else some (A, B, false)
  let before := (order.zip order.tail).flatMap fun (l, next) =>
    l.flatMap fun A => next.map fun B => (A, B, true)
  return (i, hold, together ++ before) :: (← (m.seesAt i).mapM fun (w, j) => w.given j).flatten

/-- A model of `A` on the frame of `m`: the worlds of `m`, as they are below one another, with
letters and orders for which `A` holds at the first, if there are any, and for which what `m`
gives of a world is so: the sentences written for its letters hold there, and the boxed
formulas of its order are witnessed as it has them, if they first hold there. Fails as `given`
does. The letters of a world are given in the order of `A`'s, and then of those sentences'. -/
def on (m : Model) (A : Formula) : Except String (Option Model) := do
  let ws := m.worlds.toArray
  let given ← m.given
  let hold := given.flatMap fun (i, hold, _) => hold.map (i, ·)
  let start : Search := { asked := (given.map (·.2.2)).toArray }
  let letters := (A.letters ++ hold.flatMap (·.2.letters)).eraseDups
  -- what is given is made to hold first: it is there to be met by all that the sentence asks
  let found := (hold.foldr (fun (i, B) next s => make ws B i true s next)
    (fun s => make ws A 0 true s some)) start
  return found.map fun s => (filled s letters m).trimmed

end Model

/-- Prints a model of the sentence `s` on the frame of `m`, as a Lean term or as `print` has
it, or nothing if the frame has none, or fails with `s`'s parse error, or with what is wrong
with `m` as a frame: what the wrapper has Lean evaluate, of a sentence and a frame. The frame
is the worlds of `m`, as they are below one another, and what `m` has at a world is given of
the model: each of its `letters` is a sentence that is to hold there, a letter or any other,
and its `order` is to be that of the boxed formulas in it. A world with neither is left to the
search. With `ms`, the model is to be found within that many milliseconds: it fails with
`outOfTime` if that takes longer, and the search stops there. -/
def modelOn (s : String) (m : Model) (print : Model → String := Model.lean) (ms : Nat := 0) :
    IO Unit := do
  let A ← IO.ofExcept (Formula.parse s)
  discard (IO.ofExcept m.given)
  match ← within ms fun _ => (m.on A).toOption.join with
  | none => pure ()
  | some found =>
    unless found.satisfies A do
      throw (IO.userError s!"the search made a model in which {A} doesn't hold: {found.lean}")
    IO.print (print found)

end Tableau
