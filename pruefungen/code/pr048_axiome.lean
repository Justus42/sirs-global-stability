import SIRS

/-!
Prüfung von Pull Request 48: Axiome der genannten Sätze und Abhängigkeiten.
Aufruf in `lean/` nach dem Bau: `lake env lean ../pruefungen/code/pr048_axiome.lean`
-/

open Lean

#print axioms SIRS.TwoStage.thresholdTheorem
#print axioms SIRS.TwoStage.exists_lyapunov_function
#print axioms SIRS.TwoStage.Vdot_eq
#print axioms SIRS.TwoStage.Vdot_neg
#print axioms SIRS.TwoStage.extinction_of_R0_le_one
#print axioms SIRS.TwoStage.inner_of_infected
#print axioms SIRS.TwoStage.Params.nextGen_isIrreducible_iff
#print axioms SIRS.TwoStage.latencyTheorem_of_thresholdTheorem
#print axioms SIRS.TwoStage.Examples.ringBoth_valid
#print axioms SIRS.TwoStage.Examples.ringBoth_R0
#print axioms SIRS.TwoStage.Examples.ringBoth_stable
#print axioms SIRS.TwoStage.Examples.ringFirstOnly_valid
#print axioms SIRS.TwoStage.Examples.ringFirstOnly_R0
#print axioms SIRS.TwoStage.Examples.ringFirstOnly_extinction
#print axioms SIRS.ThreeStage.eq_endemic
#print axioms SIRS.ThreeStage.endemic_equilibrium
#print axioms SIRS.ThreeStage.growing_le
#print axioms SIRS.ThreeStage.not_stable
#print axioms SIRS.ThreeStage.not_thresholdLaw

/-- Der Sonderfall, zusammengesetzt. -/
example : SIRS.Latency.ThresholdTheorem :=
  SIRS.TwoStage.latencyTheorem_of_thresholdTheorem SIRS.TwoStage.thresholdTheorem

/-- Alle Konstanten aus `SIRS`, von denen `n` abhängt. -/
partial def deps (env : Environment) (n : Name) (seen : NameSet) : NameSet := Id.run do
  if seen.contains n || !(`SIRS).isPrefixOf n then return seen
  let mut s := seen.insert n
  let some c := env.find? n | return s
  for m in c.getUsedConstantsAsSet do
    s := deps env m s
  return s

run_meta do
  let env ← getEnv
  let test (a b : Name) := do
    unless env.contains a && env.contains b do throwError "unbekannt: {a} {b}"
    logInfo m!"{a} benutzt {b}: {(deps env a {}).contains b}"
  let lt := `SIRS.TwoStage.latencyTheorem_of_thresholdTheorem
  -- der Sonderfall darf den alten Satz nicht selbst benutzen
  test lt `SIRS.Latency.thresholdTheorem
  test lt `SIRS.Latency.Vdot_neg
  -- κ ≤ γ im Fall R0 ≤ 1
  test `SIRS.TwoStage.extinction_of_R0_le_one `SIRS.TwoStage.Params.Valid.κ_le_γ
  test `SIRS.TwoStage.tendsto_of_not_infected `SIRS.TwoStage.Params.Valid.κ_le_γ
  test `SIRS.TwoStage.stable_and_tendsto `SIRS.TwoStage.Params.Valid.κ_le_γ
