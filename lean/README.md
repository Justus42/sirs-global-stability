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
| `SIRS/LateWaning/` | the same with two states of protection, one after the other, where protection can also be lost directly from the first one; the risk of losing it may rise, stay constant or fall with time, differently in each city. With `ε = 0` it is the theorem of `SIRS/ImmuneStages/` |
| `SIRS/ImmuneBirths/` | the same with two stages of immunity, births and deaths, `thresholdTheorem` in `Main.lean`. Cities with and without births may be mixed, and in a city with births the second stage may last for life |
| `SIRS/AgeStructure/` | one population with age structure, the model of Okuwa, Inaba and Kuniya 2019. `counterexample` in `Main.lean`: rates that satisfy all assumptions of that paper, with separable mixing and `R0` about 10, and at least three equilibria with infection. The rates are artificial. Stability is not treated. `unique_equilibrium` in `UniqueMain.lean`: under the assumptions of that paper, with separable mixing, if at almost every age the recovery rate is at most twice the rate at which immunity is lost, there is exactly one equilibrium with infection for `1 < R0` and none for `R0 ≤ 1`. `convergence` in `ConvergenceMain.lean`: under the same assumptions and `1 < R0`, every solution with infected people at some time tends to this equilibrium, uniformly in age. `two_levels` in `LevelsMain.lean`: without the condition on the rates this fails. For an artificial example with separable mixing and `R0` between 14.5 and 14.6 there are two equilibria with infection, both stable, and each attracts every solution that starts near it, with explicit bounds. `middle_level`: there is a third equilibrium between them; whether there are more is not stated. `existence` in `ExistenceMain.lean`: under the assumptions of that paper alone, also without separable mixing, every admissible state at time `0` has exactly one solution (Proposition 2.2 of the paper); `start`: every solution comes from exactly one such state; `settling`: under the assumptions of `convergence`, from every state with infected people there is exactly one solution, and it tends to the equilibrium. `level_starts` in `LevelStartsMain.lean`: in the example of `two_levels`, every admissible state at time `0` near one of the two equilibria has exactly one solution, and it tends to that equilibrium; there are such states with another number of infected people. `sharp` in `SharpMain.lean`: the factor 2 is sharp. For every `c > 2` there are rates that satisfy the same assumptions, with recovery exactly `c` times as fast as loss of immunity at every age, `1 < R0` and at least three equilibria with infection. The maximal age may depend on `c`. `threshold` puts both sides together. `low_level` in `ShortMain.lean`: under the assumptions of that paper, with separable mixing, if recovery is at least as fast as `γ₀` and immunity is lost at most at the rate `δ₀ ≤ γ₀`, there is at most one equilibrium with infection whose force of infection is at most `(√γ₀ - √δ₀) ^ 2` at almost every age. `low_transmission`: under the same assumptions there is exactly one equilibrium with infection if `1 < R0` and the force of infection, if everybody were infected, is at most `γ₀ + (√γ₀ - √δ₀) ^ 2`. Both also with numbers for infections of at most 14 days and immunity of at least half a year. |
| `SIRS/AgeGroups/` | SIR with age groups and lifelong immunity, the model of Tudor 1985, and his conjecture that for `S(A) > 0` the interior equilibrium is unique, stable, and attracts every start with infection. `at_most_three` in `Unique.lean`: with at most three groups there is at most one equilibrium with infection in every group, for all rates and contacts. `fourGroups_theorem` in `Examples.lean`: an example with four groups and three interior equilibria. `threeGroups_theorem` in `Instability.lean`: an example with three groups whose only interior equilibrium is not stable. `threeGroups_miss` in `Miss.lean`: in the same example, close to every state there are starts with infection whose solution does not tend to this equilibrium. **`conjecture_fails` in `Main.lean`: the conjecture is false for four groups in its first half and for three groups in its second half, because the equilibrium is not stable**, also if all rates and contacts are positive. The rates are artificial. For the special contacts that the paper uses for measles, stability stays open |
| `SIRS/InfectionAge/` | one population, SIRS with two exponential stages of protection and an arbitrary measurable course of infectivity, `lam a ≤ C * P.stillProtected a`; births and deaths at the same rate `m ≥ 0` are included. In `Main.lean`: `exactlyOneCourse`, every admissible start has exactly one course; `endemicLevel`, for `1 < R0` there is exactly one equilibrium with infection; `settling`, for `1 < R0` every course whose start contains infection tends to it. `Controls.lean` checks that the definitions mean what they should. All statements are in `Statement.lean`. The proof uses a Lyapunov function, see `verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md` |
| `SIRS/InfectionNetwork/` | the same model in finitely many cities, every city with its own rates and every pair of cities with its own arbitrary course of infectivity. In `Main.lean`: `exactlyOneCourse`; `endemicLevel`, for an irreducible network with `1 < R0` there is exactly one equilibrium with infection; `settling`, there every course whose start contains infection that reaches at least one city tends to it in every city. `Controls.lean` checks the definitions; a single city is the model above. All statements are in `Statement.lean`. The proof adds the Lyapunov functions of the cities with weights, see `verallgemeinerung/schutzverlauf-sirs-netz-lean/BEWEIS.md` |
| `SIRS/FixedProtection/` | one population, SIRS in which everybody is protected for the same fixed time. In `Main.lean`: `wavesExist`, there are permanent periodic waves with arbitrarily large swings, also for arbitrarily long protection; `waveInNumbers`, one of them with `R0` between 3.2 and 3.6. In `Compare.lean`: `onlyTheDistributionMatters`, with the same mean infectivity, the same earlier infections and the same mean time of protection, but the two exponential stages of `SIRS/InfectionAge/`, the course tends to the equilibrium; `uniqueCourse` and `ordinaryCase` check that the past determines the course and that both directories describe the same model. That such waves exist has long been known. Stability is not treated. All statements are in `Statement.lean`, see `verallgemeinerung/feste-schutzdauer-lean/BEWEIS.md` |
| `SIRS/ProtectionSpread/` | the model of `SIRS/FixedProtection/` with an arbitrary distribution of the time of protection with finite positive mean. In `Main.lean`: `littleVariationGivesWaves`, if the standard deviation is at most 48.34 percent of the mean, then for every `R0 > 1` close enough to `1` there are an admissible course of infectivity and a permanent periodic wave; `wavesExist`, the same with an explicit range of `R0` whenever the mean of `sin (ω x)` is negative for some `ω > 0`; `gammaWaves`, the same for every gamma distribution of shape `k > 2`; `leastVariation` and `leastVariationSharp`, if these means are never negative, the variation is at least `√(π² / 8 - 1)`, and this bound is attained. The course of infectivity is constructed to fit the distribution, so nothing is said about a given disease. Stability and the size of the waves are not treated. All statements are in `Statement.lean`, see `verallgemeinerung/schutzschwankung-lean/BEWEIS.md` |
| `SIRS/Unified/` | **the main theorem** `Unified.thresholdTheorem`: births, three death rates, vaccination and saturation at once |
| `SIRS/Unordered/` | the main model with arbitrary positive death rates; for `1 < R0` convergence if every city satisfies one of two conditions |
| `SIRS/Unordered/Counterexample/` | without these conditions a solution with infection need not converge: `counterexample` in `Final.lean`, a network of 400 cities with extreme rates (`R0` about `5 * 10 ^ 14`). `Main.lean` derives it from a `Certificate` for a simpler limit model, `CertificateData/` proves that one exists, with 4.4 MB of numbers that the kernel checks |
| `SIRS/FatalNetwork/Counterexample/` | without (A), (B), (C) of `SIRS/FatalNetwork/Statement.lean` a solution with infection need not converge: `counterexample` in `Final.lean`, a network of 400 cities with extreme rates (`R0` about `5 * 10 ^ 14`). In half of the cities immunity is lost, the susceptible are vaccinated and the immune die from the additional causes. It uses the `Certificate` of `SIRS/Unordered/Counterexample/` |
| `SIRS/VaccinatedStages/` | one city, two infectious stages with vaccination: Conjecture 15 of arXiv 2109.05122 for `α > 0`, `γ + μ > 0`, all other rates `≥ 0` and every `R0 > 1`, including lifelong immunity |
| `SIRS/VaccinatedNetwork/` | any number of cities, two infectious stages with vaccination. **`everyNetworkTheorem` in `GeneralMain.lean`: the whole threshold behaviour of every network, without any condition on the rates** apart from `Params.Basic`: `α, γ + μ, δ + μ > 0`, all other rates `≥ 0`, and an irreducible network. All rates may differ between the cities, and immunity may last for life in some or all of them. The older theorems are kept: `lifelongThresholdTheorem` and `coveredLifelongTheorem` (`PermanentMain.lean`), `simpleThresholdTheorem` and `coveredThresholdTheorem` (`CoveredMain.lean`), `networkTheorem` and `ratesTheorem` (`Main.lean`) all have conditions on the rates of every city. `lifelongUnconditionalTheorem` and `unconditionalTheorem` have none, but do not contain the convergence for `1 < R0` |
| `SIRS/FatalNetwork/` | the same model with additional deaths in both infectious stages and among the immune, and with vaccination of the newborn; the size of a city may change. **`fatalTheorem` in `Main.lean`: the whole threshold behaviour if every city satisfies (A), (B) or (C)** of `Statement.lean`: nobody dies from the disease; or a condition on the rates; or immunity lasts for life. `unconditionalTheorem` holds without these conditions, but for `1 < R0` it contains neither the stability of the equilibrium with infection nor the convergence to it, and for `R0 ≤ 1` it states extinction and stability only if every city has `ν = 0`, `dZ = 0` or `δ = 0`. `FatalTheorem.everyNetworkTheorem` in `SpecialCase.lean` derives the theorem of the row above from the new one |
| `SIRS/FatalNetwork/Wider*.lean`, `Shift.lean` | the network theorem under a weaker condition: in cities that vaccinate the susceptible and where immunity is lost, the immune may have additional deaths, if their rate is at most that of the infected in each of the two stages. For `1 < R0` such a city also needs `0 < γ` and one of two inequalities, as in (B). **`widerFatalTheorem`** and `widerExtinctionTheorem` in `WiderMain.lean`, stated in `WiderStatement.lean`. Such a city is a city without additional deaths of the immune in other units (`Shift.lean`), so both follow from the row above. `WiderExample.lean`: a network that only the wider condition covers |
| `SIRS/TwoVariants/` | two variants with full cross-immunity that wanes, on a network. `threeCityTheorem` in `Main.lean` is about one example with three cities: there is exactly one equilibrium with both variants and it is not stable, each variant alone settles at its own equilibrium, and each can invade the equilibrium of the other. **`persistenceTheorem` in `Persistence.lean`: any number of cities, infection rates `≥ 0` and an irreducible network for each variant, all other rates positive, each variant alone with `R0 > 1`: if each variant can invade the equilibrium of the other, both persist in all cities, with a lower bound that does not depend on the start.** `threeCityPersistence` applies it to the example. The size of the bound is not given, and it is not described whether solutions settle or oscillate |
| `Challenge.lean` | the statements selected for the Palomar registry, with Mathlib as the only import and without proofs |
| `Solution.lean` | the same statements, proved from `SIRS/` |
| `comparator.json`, `formalization.yaml` | settings and metadata for Palomar |
| `ChallengeSAIRS.lean`, `SolutionSAIRS.lean`, `comparator-sairs.json` | the same for Conjecture 15 of arXiv 2109.05122. This was meant as a second entry and was withdrawn on 24 December 2026. It is still built and audited, but `scripts/check.sh` no longer compares the statements with the proofs. Its texts and metadata are in [`../palomar-vermutung-15/`](../palomar-vermutung-15/EXPLAINER.md) |
| `ChallengeNetworkSAIRS.lean`, `SolutionNetworkSAIRS.lean`, `comparator-network-sairs.json` | a separate entry: `widerFatalTheorem` and `widerExtinctionTheorem` of `SIRS/FatalNetwork/WiderMain.lean`, `unconditionalTheorem` of `SIRS/FatalNetwork/Main.lean` and `counterexample` of `SIRS/FatalNetwork/Counterexample/Final.lean`, with names close to those of arXiv 2202.02993. With one city it contains Conjecture 15. See [`../palomar-netzsatz/`](../palomar-netzsatz/CHECKLISTE.md) |
| `ChallengeAgeSIRS.lean`, `SolutionAgeSIRS.lean`, `comparator-age-sirs.json` | draft of a separate entry, not submitted: ten theorems of `SIRS/AgeStructure/` (`unique_equilibrium`, `settling`, `sharp`, `threshold`, `two_levels`, `middle_level`, `level_starts`, `low_level`, `low_level_numbers`, `low_transmission_numbers`). See [`../palomar-altersstruktur/`](../palomar-altersstruktur/CHECKLISTE.md) |
| `ChallengeWaningSIRS.lean`, `SolutionWaningSIRS.lean`, `comparator-waning-sirs.json` | draft of a separate entry, not submitted: eighteen theorems, namely `exactlyOneCourse`, `endemicLevel` and `settling` of `SIRS/InfectionAge/`, `SIRS/InfectionNetwork/` and `SIRS/InfectionResponse/`, `onePopulation` and `exampleResponses` of the last one, the five theorems of `Main.lean` and `Compare.lean` in `SIRS/FixedProtection/`, and `littleVariationGivesWaves` and `gammaWaves` of `SIRS/ProtectionSpread/`. See [`../palomar-sirs-einpendeln/`](../palomar-sirs-einpendeln/CHECKLISTE.md) |
| `SIRS/TwoCity/ClassicalConvergence.lean` | two cities: convergence under the conditions of `Classical.lean` |
| `controls/Controls/` | deliberately inadmissible proofs that the check must reject after building them |
| `controls/scan/` | texts that must be rejected before anything is built |
| `scripts/check.sh` | the acceptance check run by GitHub Actions |
| `scripts/scope.py` | decides whether a change needs that check at all |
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
- `Challenge.lean`, `ChallengeSAIRS.lean`, `ChallengeNetworkSAIRS.lean`, `ChallengeAgeSIRS.lean` and `ChallengeWaningSIRS.lean` may only import Mathlib. They are the only files with gaps, each as the
  whole proof of a theorem that is listed in the `comparator*.json` of the same entry. Nothing may import them.
- `scripts/check.sh compare` checks that `Solution.lean`, `SolutionNetworkSAIRS.lean`, `SolutionAgeSIRS.lean` and `SolutionWaningSIRS.lean` prove exactly these statements, with the Lean kernel and two
  independent ones. It needs `bwrap` and a checkout in which nothing was built. Each entry gets its own fresh `.lake`:
  between two comparisons the script deletes that folder and downloads Mathlib's files again.

## What a green check means

The full check runs unless only files outside `lean/` and `.github/` changed; Lean files and `.git…` files count
everywhere. Then the log says `LEAN CHECK NOT RUN` and names the commit of `main` with the same Lean files.
On `main` this needs a successful run for the state before, so a green check there always goes back to a full
one. In a pull request it only says that the Lean files are those of `main`. In doubt everything runs.

After a full check:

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
