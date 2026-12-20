import Lean

/-! Optional per-module kernel replay of a standard (non-module-system) Lean source.
    Usage: lean --run Replay.lean Kimberling23
    Each module is checked against its own imported dependencies.
    Invoke the script for all modules to cover the whole project.
-/
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw <| IO.userError "Pass at least one module name"
  for file in args do
    let (md, _) ← readModuleData (← findOLean file.toName)
    let env ← importModules md.imports {} 0
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Axiom in {file}: {ci.name}"
      decls := decls.insert ci.name ci
    let checked ← env.replay decls
    for (nm, _) in decls.toList do
      unless (checked.toKernelEnv.find? nm).isSome do
        throw <| IO.userError s!"Missing after replay: {nm}"
    IO.println s!"PASS {file} ({decls.size} safe declarations)"
    let goals := if file == "Kimberling23" then
        [`Kimberling.characterization, `Kimberling.monic_characterization,
         `Kimberling.slow_but_jumps, `Kimberling.slow_growth,
         `Kimberling.beatty_hole, `Kimberling.countable_ratio_cap]
      else if file == "GaussianFC" then [`GaussianFC.primitive]
      else []
    let full ← importModules #[{module := file.toName}] {} 0
    for goal in goals do
      if env.contains goal then throw <| IO.userError "Target was already imported"
      let some (.thmInfo _) := checked.toKernelEnv.find? goal
        | throw <| IO.userError "Missing theorem"
      let (axs, _) ← (collectAxioms goal : CoreM (Array Name)).toIO
        { fileName := file, fileMap := default } { env := full }
      let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
      unless axs.all (fun n => allowed.contains n) do
        throw <| IO.userError s!"Unexpected axiom among {axs}"
      IO.println s!"PASS {goal} {axs}"
