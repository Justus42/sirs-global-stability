module

public import Lean

/-!
Prints every constant of the given modules: name, kind, hash of the type and, except for theorems, hash of
the value. Run it before and after the conversion to the module system and compare the two lists.

    cd lean && lake env lean --run ../palomar/umstellung/ExportConstants.lean Module₁ Module₂ …
-/

open Lean

public unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  for mod in mods do
    let some idx := env.getModuleIdx? mod | IO.eprintln s!"{mod} not found"; return 2
    for n in env.header.moduleData[idx.toNat]!.constNames do
      let some c := env.find? n | IO.eprintln s!"{n} not found"; return 2
      let kind := match c with
        | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "inductive"
        | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"
      let value := match c with
        | .defnInfo d => s!"{d.value.hash}" | .opaqueInfo d => s!"{d.value.hash}" | _ => "-"
      IO.println s!"{mod} {n} {kind} {c.levelParams} {c.type.hash} {value}"
  return 0
