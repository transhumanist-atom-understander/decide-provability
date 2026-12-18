import Lean.Data.Json
import RTableau

/-! The executable `decider`: what the Python wrapper talks to. It reads requests from its
input, one to a line, and writes its answer to each on a line of its output, both JSON, until
its input ends.

A request is an object. `ask` says what is asked: of the tableau for `sentence`, whether it is
`closed`, its `tex`, its `lean` file, or the `models_lean` or `models_tex` of its open branches;
the `sentence_tex` of `sentence`, or its `letters`; the `argument` from `premises`, a list of
sentences, to `sentence`, which is the sentence that says it follows from them; of `model`, a Lean term, whether `sentence`
is `satisfied` by it, its `model_tex`, or its `model_letters`; or a `model_on` it, as a frame,
of `sentence`. `latex`, where LaTeX is asked for, is an object that has, for a sentence letter,
what to print for it: a letter it doesn't have is printed as it is.

An answer is `{"ok": ...}` with what was asked for, or `{"error": ...}` with what is wrong with
the sentence or the model as written. The models are answered one at a time: the first, and
then the next to each `{"ask": "next"}`, the tableau being built as far as that one, until
`{"done": true}`; `skip` is how many to leave out first. Nothing else is kept from one request
to the next: other things can be asked before the next model is, and asking for models again
is what drops what was left of the last. Nothing
stops an answer that is long in coming, short of killing the process, which starts again in a
few milliseconds: so that is what a timeout is. -/

open Lean (Json ToJson toJson)
open Tableau

/-- What is answered: one thing, or things one at a time, each when it is asked for. -/
inductive Answer
  | one (value : Json)
  | each (values : Lazy (Except String Json))

def answer (request : Json) : Except String Answer := do
  let on (rule : String) := (request.getObjVal? "rules" >>= (·.getObjValAs? Bool rule)).toOption.getD true
  let r : Rules := { transitive := on "transitive", loeb := on "loeb", persistent := on "persistent",
                     total := on "total", acyclic := on "acyclic" }
  let sentence : Except String Formula := request.getObjValAs? String "sentence" >>= Formula.parse
  let model : Except String Model := request.getObjValAs? String "model" >>= Model.parse
  let style := Formula.Style.texWith fun a =>
    (request.getObjVal? "latex" >>= (·.getObjValAs? String a)).toOption
  /- The models of the open branches, as they are written, those written the same once, without
  the first `skip` of them: for an asker that was at that one when it asked something else. -/
  let written (A : Formula) : Lazy String :=
    ((models A r).distinct fun ws => (Worlds.model ws).merged.lean).drop
      ((request.getObjValAs? Nat "skip").toOption.getD 0)
  let one {α : Type} [ToJson α] (value : α) : Except String Answer := return .one (toJson value)
  match ← request.getObjValAs? String "ask" with
  | "closed" => one (closes (← sentence) r)
  | "tex" => one ((Tableau.of (← sentence) r).tex style)
  | "lean" => one (Tableau.of (← sentence) r).lean
  | "models_lean" => return .each ((written (← sentence)).map fun m => .ok (toJson m))
  | "models_tex" =>
    return .each ((written (← sentence)).map fun m =>
      (Model.parse m >>= (·.worlds r)).map fun ws => toJson (Worlds.tex ws style r))
  | "sentence_tex" => one ((← sentence).render style)
  | "letters" => one (← sentence).letters
  | "argument" =>
    let premises ← (← request.getObjValAs? (List String) "premises").mapM Formula.parse
    one (toString (Formula.argument premises (← sentence) r.transitive))
  | "satisfied" =>
    let (ws, A) := (← (← model).worlds r, ← sentence)
    if let some found := Worlds.wrong ws A r then throw found
    one (Worlds.satisfies ws A r)
  | "breaks" =>
    let found := Worlds.violations (← (← model).worlds r) (← sentence) r true
    return .one (Json.mkObj ((found.filter (r.off.contains ·.1)).map fun (rule, what) => (rule, toJson what)))
  | "model_tex" => one (Worlds.tex (← (← model).worlds r) style r)
  | "model_letters" => one (Worlds.alphabet (← (← model).worlds r))
  | "model_on" =>
    let A ← sentence
    match ← (← model).on A r with
    | none => return .one Json.null
    | some found =>
      unless Worlds.satisfies found A r do
        throw s!"the search made a model in which {A} doesn't hold: {(Worlds.model found).lean}"
      one (Worlds.model found).lean
  | ask => throw s!"{ask} is not something to ask"

partial def main : IO Unit := do
  let (stdin, stdout) := (← IO.getStdin, ← IO.getStdout)
  let say (answer : Json) : IO Unit := do stdout.putStrLn (Json.compress answer); stdout.flush
  let failed (e : String) := Json.mkObj [("error", e)]
  /- The first of `values`, which is where it is worked out, and the rest to go on with. -/
  let next (values : Lazy (Except String Json)) : IO (Lazy (Except String Json)) :=
    match values with
    | .nil => do say (Json.mkObj [("done", true)]); return .nil
    | .cons (.ok value) rest => do say (Json.mkObj [("ok", value)]); return rest.get
    | .cons (.error e) _ => do say (failed e); return .nil
  /- `left` is what is still to be given of the last thing asked that is given one at a time. -/
  let rec serve (left : Lazy (Except String Json)) : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    match Json.parse line with
    | .error e => say (failed e); serve left
    | .ok request =>
      if request.getObjValAs? String "ask" matches .ok "next" then serve (← next left) else
      match answer request with
      | .ok (.one value) => say (Json.mkObj [("ok", value)]); serve left
      | .ok (.each values) => serve (← next values)
      | .error e => say (failed e); serve left
  serve .nil
