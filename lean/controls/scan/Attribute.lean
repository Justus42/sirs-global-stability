import SIRS.Model

@[tactic Lean.Parser.Tactic.skip] def hook : Lean.Elab.Tactic.Tactic := fun _ => pure ()
