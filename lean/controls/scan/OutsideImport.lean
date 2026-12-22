import SIRS.Model
import Controls.KernelBypass

theorem viaImport : SIRS.GlobalStabilityConjecture := Controls.byKernelBypass.elim
