import SIRS.Model
import Controls.KernelBypass

/-! Negative control: the conjecture "proved" with a false statement from a module that is not
checked. The axiom list is clean and the kernel accepts this file, because the replay trusts
imports. The import check of the audit must reject it. -/

theorem Controls.byOutsideImport : SIRS.GlobalStabilityConjecture :=
  Controls.byKernelBypass.elim
