import Lean
open Lean
/-- One walk through all terms below every constant of the given modules, ignoring stored axiom lists. -/
def walk (env : Environment) (start : Array Name) : NameSet × Nat := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := start
  let mut ax : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.find? n | ax := ax.insert (`MISSING ++ n); continue
    if c matches .axiomInfo _ then ax := ax.insert n
    for m in c.type.getUsedConstants do
      unless seen.contains m do todo := todo.push m
    if let some v := c.value? (allowOpaque := true) then
      for m in v.getUsedConstants do
        unless seen.contains m do todo := todo.push m
    if let .inductInfo i := c then
      for m in i.ctors do todo := todo.push m
  return (ax, seen.size)
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  let names := mods.toArray.flatMap fun m => env.header.moduleData[(env.getModuleIdx? m).get!.toNat]!.constNames
  let (ax, k) := walk env names
  IO.println s!"{mods.length} modules, {names.size} constants, {k} reached, axioms: {ax.toList}"
  return 0
