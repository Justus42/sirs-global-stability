module

public import SIRS.Model

@[expose] public section

@[tactic Lean.Parser.Tactic.skip] meta def hook : Lean.Elab.Tactic.Tactic := fun _ => pure ()
