module
public import SIRS.Unordered.Counterexample.CertificateData.Main
open SIRS.Unified.Unordered.Counterexample
/-! Reviewer's check: the facts of section 6 as BEWEIS.md uses them. -/
example : m = 399 / 2000 ∧ c = 2847 / 10 ^ 6 := by unfold m c; norm_num
example (j : Fin 200) : prev j = j - 1 := rfl
example : Nonempty (Certificate (Fin 200) prev) := exists_certificate
example (z q : Fin 200 → ℝ) (j) : rhs prev z q (.inl j) = m * (1 / z j - 1 / (q (j - 1) * z (j - 1))) := rfl
example (z q : Fin 200 → ℝ) (j) : rhs prev z q (.inr j) = 20 * c * (1 / q j - z j) := rfl
#print axioms exists_certificate
#print axioms Certificate.linearise
#print axioms Certificate.pred_le
