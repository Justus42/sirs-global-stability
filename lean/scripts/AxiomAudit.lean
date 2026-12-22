module

public import Lean

/-!
Axiom audit. Usage: `lake env lean --run scripts/AxiomAudit.lean Module₁ Module₂ …`

Looks at *every* declaration of the given modules (private and auto-generated ones too) and fails
if one of them depends on an axiom other than `propext`, `Classical.choice`, `Quot.sound`.
`sorry` shows up as `sorryAx`; `native_decide` shows up as an axiom about compiled code.

It also fails if the given modules import, directly or not, a module that is neither given nor part
of Lean, Mathlib and Mathlib's own dependencies: nobody would replay that module in the kernel.
-/

open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- First name components of modules that are trusted without a check of our own. -/
def trustedRoots : List Name := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq,
  `Plausible, `ProofWidgets, `ImportGraph, `LeanSearchClient, `Cli]

public unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "AxiomAudit: no modules given"
    return 2
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  let mut bad := 0
  for m in env.header.moduleNames do
    unless mods.contains m || trustedRoots.contains m.getRoot do
      bad := bad + 1
      IO.eprintln s!"UNCHECKED IMPORT: {m}"
  for mod in mods do
    let some idx := env.getModuleIdx? mod
      | IO.eprintln s!"AxiomAudit: module {mod} not found"; return 2
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut used : NameSet := {}
    for n in names do
      let (axs, _) ← (collectAxioms n : CoreM _).toIO
        { fileName := "<audit>", fileMap := default } { env }
      for a in axs do
        used := used.insert a
        unless allowedAxioms.contains a do
          bad := bad + 1
          IO.eprintln s!"FORBIDDEN AXIOM: {n} depends on {a}"
    IO.println s!"{mod}: {names.size} declarations, axioms used: {used.toList}"
  return if bad == 0 then 0 else 1
