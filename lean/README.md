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
| `SIRS/Threshold/` | the whole threshold behaviour of the basic model, `thresholdTheorem` |
| `SIRS/Demography/` | the same with births and deaths; also the general definitions `Solves`, `StableIn`, `ThresholdLaw` |
| `SIRS/Latency/` | the same with a latent period |
| `SIRS/TwoStage/` | the same with two infectious stages; `ThreeStages.lean`: a counterexample with three |
| `SIRS/Stages/` | the same with any number of infection stages and one recovery rate per city |
| `SIRS/ImmuneStages/` | the same with two stages of immunity; `ThreeStages.lean`: a counterexample with three |
| `SIRS/Unified/` | **the main theorem** `Unified.thresholdTheorem`: births, three death rates, vaccination and saturation at once |
| `SIRS/Unordered/` | the main model with arbitrary positive death rates; for `1 < R0` convergence if every city satisfies one of two conditions |
| `SIRS/Unordered/Counterexample/` | without these conditions a solution with infection need not converge: `counterexample` in `Final.lean`, a network of 400 cities with extreme rates (`R0` about `5 * 10 ^ 14`). `Main.lean` derives it from a `Certificate` for a simpler limit model, `CertificateData/` proves that one exists, with 4.4 MB of numbers that the kernel checks |
| `SIRS/VaccinatedStages/` | one city, two infectious stages with vaccination: Conjecture 15 of arXiv 2109.05122 for `α > 0`, `γ + μ > 0`, all other rates `≥ 0` and every `R0 > 1`, including lifelong immunity |
| `SIRS/VaccinatedNetwork/` | any number of cities, two infectious stages with vaccination. Always assumed (`Params.Valid`): `α, δ, γ + μ > 0` and an irreducible network, so lifelong immunity (`δ = 0`) is excluded there. **`lifelongThresholdTheorem` in `PermanentMain.lean` admits it** (`Params.Basic`: `δ + μ > 0` instead of `δ > 0`): the whole threshold behaviour if every city satisfies `κ ≤ γ` or `δ + ν ≤ γ` or `δ = 0`. For `δ > 0`, `simpleThresholdTheorem` in `CoveredMain.lean`: the whole threshold behaviour if **every city satisfies `κ ≤ γ` or `δ + ν ≤ γ`**; `coveredThresholdTheorem` is a little more general. `unconditionalTheorem`, without any further condition: if `R0 ≤ 1`, the disease dies out; if `1 < R0`, the state without infection is not stable and there is exactly one equilibrium with infection. Convergence for `1 < R0` in the remaining cases (`γ < κ` and short immunity) is open for networks, so this does not contain `VaccinatedStages/` as a special case. The older `networkTheorem` and `ratesTheorem` need the stronger conditions (d) or (e) of `Statement.lean` |
| `Challenge.lean` | the statements selected for the Palomar registry, with Mathlib as the only import and without proofs |
| `Solution.lean` | the same statements, proved from `SIRS/` |
| `comparator.json`, `formalization.yaml` | settings and metadata for Palomar |
| `ChallengeSAIRS.lean`, `SolutionSAIRS.lean`, `comparator-sairs.json` | the same for a second, separate entry: Conjecture 15 of arXiv 2109.05122. Its texts and metadata are in [`../palomar-vermutung-15/`](../palomar-vermutung-15/EXPLAINER.md) |
| `ChallengeNetworkSAIRS.lean`, `SolutionNetworkSAIRS.lean`, `comparator-network-sairs.json` | **draft** of a third, separate entry: the threshold theorem of `SIRS/VaccinatedNetwork/PermanentStatement.lean`, for `1 < R0` under its conditions, in the letters of arXiv 2202.02993. Not yet reviewed. See [`../palomar-netzsatz/`](../palomar-netzsatz/CHECKLISTE.md) |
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

A plain-language account is in [`../palomar/EXPLAINER.md`](../palomar/EXPLAINER.md). The proofs were written by an AI model
(Claude Opus 5.6). All contributions, by AI models and by the maintainer, are listed there and in `formalization.yaml`.

## Rules for the files

- Every Lean file has a module header: `module`, then only `public import …` lines, then `@[expose] public section`,
  with at most one comment `/-! … -/` in between. `SIRS.lean` has no section.
- The words `public`, `expose`, `meta` and `import` may not occur elsewhere, not even in comments.
- `Challenge.lean`, `ChallengeSAIRS.lean` and `ChallengeNetworkSAIRS.lean` may only import Mathlib. They are the only files with gaps, each as the
  whole proof of a theorem that is listed in the `comparator*.json` of the same entry. Nothing may import them.
- `scripts/check.sh compare` checks that the three solution files prove exactly these statements, with the Lean kernel and two
  independent ones. It needs `bwrap` and a checkout in which nothing was built. Each entry gets its own fresh `.lake`:
  between two comparisons the script deletes that folder and downloads Mathlib's files again.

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
