# Lean part

Lean and Mathlib are pinned to v4.37.1 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json`).

| File | Content |
|---|---|
| `SIRS/Model.lean` | model, `R0`, endemic equilibrium, the conjecture as a `Prop` (the statement only) |
| `SIRS/Lyapunov.lean` | the function `V`, its derivative along solutions, "`V` decreases" as a `Prop` |
| `SIRS/OneCity.lean` | one city: `V' ≤ 0` (known result, used as positive control) |
| `SIRS/Examples.lean` | concrete rates that satisfy the hypotheses, for one and two cities |
| `SIRS/TwoCity/Classical.lean`, `ClassicalExample.lean` | two cities: explicit weights and a condition under which the classical `V` strictly decreases |
| `SIRS/TwoCity/Coupled*.lean` | two cities: the function `V` with a coupled logarithm |
| `SIRS/Dynamics/Existence.lean` | any number of cities: solutions exist for all times, are unique and stay admissible |
| `SIRS/Dynamics/Positivity.lean` | any number of cities: the infection reaches every city at once and stays |
| `SIRS/Dynamics/Convergence.lean`, `ClassicalV.lean` | any number of cities: a strictly decreasing function forces convergence |
| `SIRS/Dynamics/Equilibrium.lean` | any number of cities: an endemic equilibrium exists if `1 < R0` |
| `SIRS/FastWaning/` | any number of cities: convergence if immunity is lost fast enough |
| `SIRS/Global/` | any number of cities, all rates: `globalStabilityConjecture`, the proof of the conjecture as stated in `Model.lean` |
| `SIRS/TwoCity/ClassicalConvergence.lean` | two cities: convergence under the conditions of `Classical.lean` |
| `controls/Controls/` | deliberately inadmissible proofs that the check must reject after building them |
| `controls/scan/` | texts that must be rejected before anything is built |
| `scripts/check.sh` | the acceptance check run by GitHub Actions |
| `MATHLIB.md` | what Mathlib offers and what is missing (German) |

```sh
cd lean
lake exe cache get
scripts/check.sh
```

## What a green check means

- `SIRS/` has no gap and depends on no axiom except `propext`, `Classical.choice`, `Quot.sound`.
- The Lean kernel accepted every declaration again, on a machine that never ran code from proof files.
- `SIRS/` imports nothing but itself, Mathlib and Mathlib's dependencies. There are no symbolic links and no
  Lean files that the check would skip inside `lean/`. Lean files elsewhere in the repository are listed as
  `NOT CHECKED`.

## What it does not mean

- **It does not say that a statement means what its name suggests.** A reader has to compare them.
- **The check comes from the pull request it checks.** A pull request that changes `.github/workflows/`,
  `scripts/`, `controls/`, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` can weaken the check. No
  script in this repository can prevent that, so such changes have to be read with this question in mind.
- **The source check is a list of forbidden words.** It blocks the known ways to run code during the build.
  If someone finds another one, the second machine still protects the audit itself, but compiled files could
  then differ from the source text.
- Lean, Mathlib and Mathlib's precompiled files are trusted.
