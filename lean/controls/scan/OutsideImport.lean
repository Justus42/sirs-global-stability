module

public import SIRS.Model
public import Controls.KernelBypass

@[expose] public section

theorem viaImport : SIRS.GlobalStabilityConjecture := Controls.byKernelBypass.elim
