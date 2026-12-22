module

public import SIRS.Model

@[expose] public section

/-! Negative control: the conjecture assumed as an axiom. Must be rejected. -/

axiom Controls.assumed : SIRS.GlobalStabilityConjecture

theorem Controls.byAxiom : SIRS.GlobalStabilityConjectureFor 2 := Controls.assumed 2
