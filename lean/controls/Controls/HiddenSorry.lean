module

public import SIRS.Model

@[expose] public section

/-! Negative control: the gap sits in a private lemma, and the word itself does not occur in the
final theorem. Must be rejected. -/

private theorem gap : SIRS.GlobalStabilityConjecture := by
  sorry

theorem Controls.byHiddenSorry : SIRS.GlobalStabilityConjectureFor 2 := gap 2
