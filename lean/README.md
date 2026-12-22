# Lean part

Lean and Mathlib are pinned to v4.37.1 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

| File | Content |
|---|---|
| `SIRS/Model.lean` | model, `R0`, endemic equilibrium, the conjecture as a `Prop`; no proof of the conjecture |
| `SIRS/Lyapunov.lean` | the function `V`, its derivative along solutions, "`V` decreases" as a `Prop` |
| `SIRS/OneCity.lean` | one city: `V' ≤ 0` (known result, used as positive control) |
| `SIRS/Examples.lean` | concrete rates that satisfy the hypotheses, for one and two cities |
| `controls/` | deliberately inadmissible proofs that the check must reject |
| `scripts/check.sh` | the acceptance check run by GitHub Actions |
| `MATHLIB.md` | what Mathlib offers and what is missing (German) |

```sh
cd lean
lake exe cache get
scripts/check.sh
```
