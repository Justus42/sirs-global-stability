module

public import SIRS.Model

@[expose] public section

theorem viaCompiler : (List.range 100).sum = 4950 := by decide +native
