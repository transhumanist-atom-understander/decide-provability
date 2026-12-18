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
the sentence or the model as written. Nothing is kept from one request to the next, and nothing
stops an answer that is long in coming, short of killing the process, which starts again in a
few milliseconds: so that is what a timeout is. -/

open Lean (Json ToJson toJson)
open Tableau

def answer (request : Json) : Except String Json := do
  let on (rule : String) := (request.getObjVal? "rules" >>= (·.getObjValAs? Bool rule)).toOption.getD true
  let r : Rules := { transitive := on "transitive", loeb := on "loeb", persistent := on "persistent",
                     total := on "total", acyclic := on "acyclic" }
  let sentence : Except String Formula := request.getObjValAs? String "sentence" >>= Formula.parse
  let model : Except String Model := request.getObjValAs? String "model" >>= Model.parse
  let style := Formula.Style.texWith fun a =>
    (request.getObjVal? "latex" >>= (·.getObjValAs? String a)).toOption
  match ← request.getObjValAs? String "ask" with
  | "closed" => return toJson (closes (← sentence) r)
  | "tex" => return toJson ((Tableau.of (← sentence) r).tex style)
  | "lean" => return toJson (Tableau.of (← sentence) r).lean
  | "models_lean" => return toJson (((models (← sentence) r).map fun ws => (Worlds.model ws).merged.lean).eraseDups)
  | "model_lean" => return toJson ((Tableau.model (← sentence) r).map fun ws => (Worlds.model ws).merged.lean)
  | "models_tex" =>
    let merged ← ((models (← sentence) r).map fun ws => (Worlds.model ws).merged.lean).eraseDups.mapM
      fun written => Model.parse written >>= (·.worlds r)
    return toJson (merged.map (Worlds.tex · style r))
  | "sentence_tex" => return toJson ((← sentence).render style)
  | "letters" => return toJson (← sentence).letters
  | "argument" =>
    let premises ← (← request.getObjValAs? (List String) "premises").mapM Formula.parse
    return toJson (toString (Formula.argument premises (← sentence) r.transitive))
  | "satisfied" =>
    let (ws, A) := (← (← model).worlds r, ← sentence)
    if let some found := Worlds.wrong ws A r then throw found
    return toJson (Worlds.satisfies ws A r)
  | "breaks" =>
    let found := Worlds.violations (← (← model).worlds r) (← sentence) r true
    return Json.mkObj ((found.filter (r.off.contains ·.1)).map fun (rule, what) => (rule, toJson what))
  | "model_tex" => return toJson (Worlds.tex (← (← model).worlds r) style r)
  | "model_letters" => return toJson (Worlds.alphabet (← (← model).worlds r))
  | "model_on" =>
    let A ← sentence
    match ← (← model).on A r with
    | none => return Json.null
    | some found =>
      unless Worlds.satisfies found A r do
        throw s!"the search made a model in which {A} doesn't hold: {(Worlds.model found).lean}"
      return toJson (Worlds.model found).lean
  | ask => throw s!"{ask} is not something to ask"

partial def main : IO Unit := do
  let (stdin, stdout) := (← IO.getStdin, ← IO.getStdout)
  let rec serve : IO Unit := do
    let line ← stdin.getLine
    if line.isEmpty then return
    stdout.putStrLn <| Json.compress <| match Json.parse line >>= answer with
      | .ok value => Json.mkObj [("ok", value)]
      | .error e => Json.mkObj [("error", e)]
    stdout.flush
    serve
  serve
