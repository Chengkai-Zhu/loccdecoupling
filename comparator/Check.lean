import Lean
import Comparator

/- This driver operates on trusted local Lean build artifacts. The upstream
   comparison and axiom checks receive the original proofs, never the wrappers. -/

open Lean

private def allowed := #[``propext, ``Classical.choice, ``Quot.sound]
private def quotients := #[``Quot.mk, ``Quot.lift, ``Quot.ind]

private def dependencies (env : Environment) (roots : Array Name) : IO Export.ExportedEnv := do
  let mut m : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if m.contains n then continue
    let some ci := env.find? n | throw <| IO.userError s!"Missing dependency {n}"
    m := m.insert n ci
    let refs := (Comparator.runForUsedConsts ci fun k =>
      modify (fun a : Array Name => a.push k) : StateM (Array Name) Unit).run #[] |>.2
    todo := todo ++ refs
  return ⟨m, #[]⟩

/-- Track definitions used by the statements, including the predicates
    behind the short interfaces. Exclude proof bodies from this fingerprint. -/
private def checkDefinitions (env : Environment) (targets : Array Name) : IO Unit := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := targets
  let mut entries : Array String := #[]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Decoupling).isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let some ci := env.find? n | throw <| IO.userError s!"Unknown project declaration {n}"
    todo := todo ++ ci.type.getUsedConstants
    if let .thmInfo _ := ci then continue
    let body := ci.value? (allowOpaque := true)
    if let some value := body then todo := todo ++ value.getUsedConstants
    if let .inductInfo i := ci then todo := (todo ++ i.ctors.toArray) ++ i.all.toArray
    if let .ctorInfo c := ci then todo := todo.push c.induct
    entries := entries.push s!"{n} {hash (ci.type, body)}"
  unless !entries.isEmpty do throw <| IO.userError "No project definitions found"
  let snapshot := String.intercalate "\n" (entries.qsort (· < ·)).toList ++ "\n"
  let path := ".lake/comparator/definitions.txt"
  IO.FS.writeFile path snapshot
  unless snapshot == (← IO.FS.readFile "comparator/definitions.txt") do
    throw <| IO.userError s!"Definition drift. Compare comparator/definitions.txt with {path}"
  IO.println s!"Matched {entries.size} project definition fingerprints."

private def compareStatements (env : Environment) (solution : Export.ExportedEnv)
    (targets : Array Name) : IO Unit := do
  let mut challenge := solution.constMap
  for n in targets do
    let some (.thmInfo spec) := env.find? (n.appendAfter "_contract")
      | throw <| IO.userError s!"Missing statement for {n}"
    challenge := challenge.insert n (.thmInfo { spec with name := n })
  IO.ofExcept <| Comparator.compareAt ⟨challenge, #[]⟩ solution targets #[] #[]
  IO.ofExcept <| Comparator.checkAxioms solution targets #[] allowed
  -- Negative controls. A different type and a forbidden dependency must fail.
  let n := targets[0]!
  let some (.thmInfo t) := challenge[n]? | throw <| IO.userError "Expected a theorem"
  let changed := challenge.insert n (.thmInfo { t with type := mkConst ``True })
  if (Comparator.compareAt ⟨changed, #[]⟩ solution targets #[] #[]).isOk then
    throw <| IO.userError "Accepted a substituted theorem statement"
  if (Comparator.checkAxioms solution targets #[] #[]).isOk then
    throw <| IO.userError "Expected dependencies on standard axioms"

private def replay (solution : Export.ExportedEnv) : IO Unit := do
  let initial := (← mkEmptyEnvironment).toKernelEnv
  let constants := quotients.foldl (fun m n => m.erase n) solution.constMap
  let checked ← initial.replay constants
  for n in quotients.push ``Quot do
    unless checked.find? n == solution.constMap[n]? do
      throw <| IO.userError s!"Quotient mismatch for {n}"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let file :: modules := args | throw <| IO.userError "Expected target list and statement modules"
  let targets := (← IO.FS.lines file).map String.toName
  unless !targets.isEmpty && (Std.HashSet.ofArray targets).size == targets.size do
    throw <| IO.userError "Empty or duplicate targets"
  let env ← importModules (modules.toArray.map fun m => { module := m.toName }) {}
  let solution ← dependencies env (targets ++ allowed ++ quotients ++ #[``Quot])
  IO.println s!"Loaded {solution.constMap.size} declarations for {targets.size} results."
  compareStatements env solution targets
  checkDefinitions env targets
  IO.println "Statements and axiom dependencies match. Replaying proofs in the Lean kernel."
  (← IO.getStdout).flush
  replay solution
  IO.println s!"Kernel replay accepted all {targets.size} results."
