import Lean
open Lean

/-- Trusted judge. Loads the original module and the compiled submission without running submission code. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

partial def axiomsOf (env : Environment) (todo : List Name) (seen : NameSet) (acc : List Name) : List Name :=
  match todo with
  | [] => acc
  | n :: rest =>
    if seen.contains n then axiomsOf env rest seen acc else
    let seen := seen.insert n
    match env.find? n with
    | none => axiomsOf env rest seen (n :: acc) -- unknown constant: report it, never ignore it
    | some ci =>
      let deps := ci.type.getUsedConstants.toList ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants.toList)).getD []
      let deps := match ci with
        | .inductInfo v => v.ctors ++ deps
        | _ => deps
      axiomsOf env (deps ++ rest) seen (if ci matches .axiomInfo _ then n :: acc else acc)

def main (args : List String) : IO UInt32 := do
  let [modS, thmS] := args | IO.eprintln "usage: Verify module theorem"; return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := modS.toName }, { module := `Submission }] {} (loadExts := false)
  let some orig := env.find? thmS.toName | IO.println s!"REJECTED: original theorem {thmS} not found"; return 1
  let some sub := env.find? `Submission.result | do
    -- No full answer: audit every theorem in the file as a lemma instead. Exit 5 is never treated as an answer.
    let some idx := env.getModuleIdx? `Submission | IO.println "REJECTED: submission module missing"; return 1
    let mut names : List Name := []
    for (n, ci) in env.constants.map₁.toList do
      if env.getModuleIdxFor? n == some idx && (ci matches .thmInfo _) && !n.isInternalDetail then names := n :: names
    if names.isEmpty then IO.println "REJECTED: no theorems found"; return 1
    let bad := (axiomsOf env names {} []).filter (!allowed.contains ·)
    unless bad.isEmpty do IO.println s!"REJECTED: depends on {bad.eraseDups}"; return 1
    IO.println s!"LEMMAS ONLY (not an answer to the question): {names}"
    return 5
  unless sub matches .thmInfo _ do IO.println "REJECTED: Submission.result is not a theorem"; return 1
  unless orig.levelParams.length == sub.levelParams.length do IO.println "REJECTED: universe parameters differ"; return 1
  let t := sub.type.instantiateLevelParams sub.levelParams (orig.levelParams.map mkLevelParam)
  let verdict ← if t == orig.type then pure "PROVED" else if t == mkApp (mkConst ``Not) orig.type then pure "DISPROVED"
    else IO.println "REJECTED: the statement is neither the original theorem nor its exact negation"; return 1
  let bad := (axiomsOf env [`Submission.result] {} []).filter (!allowed.contains ·)
  unless bad.isEmpty do IO.println s!"REJECTED: depends on {bad.eraseDups}"; return 1
  IO.println s!"{verdict}: {thmS}"
  return 0
