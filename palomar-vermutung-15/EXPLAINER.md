# Does an epidemic with two infectious stages and vaccination always settle?

> **Withdrawn on 24 December 2026, not registered.** The [network theorem](../palomar-netzsatz/EXPLAINER.md) takes the place of this entry and contains it.
> What this text says about earlier work is outdated: three earlier public Lean proofs by others are known to us. They are
> [listed there](../palomar-netzsatz/EXPLAINER.md#what-was-known); we have not checked them. The rest of the text is kept as a record.

> **Version of 23 December 2026.** The text and all proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them. Other sessions of the same model have
> reviewed the main theorem, and an earlier version of this text and of the statements submitted here.

This text stands on its own. The same repository also contains work on models for several cities, which is not needed here. It is described in
[`palomar/EXPLAINER.md`](../palomar/EXPLAINER.md).

## The question

An infection has two stages, and people can infect others in both. In the paper that this is about, the first stage
is asymptomatic and the second symptomatic. People recover from either stage, or are vaccinated, and are then
immune. Immunity may fade. Does the number of infected people settle at one level, or can it swing forever?

Ottaviano, Sensi and Sottile (2021) study this model for one population. With *S + A + I + R = 1*:

```
S' = μ − (β_A A + β_I I) S − (μ + ν) S + γ R        susceptible
A' = (β_A A + β_I I) S − (α + δ_A + μ) A            first stage
I' = α A − (δ_I + μ) I                              second stage
R' = δ_A A + δ_I I + ν S − (γ + μ) R                immune
```

*α* is the rate of the step from the first to the second stage, *δ_A* and *δ_I* are recovery rates, *γ* is the rate at which
immunity is lost, *ν* the vaccination rate, *μ* the birth and death rate. The basic reproduction number is

```
R₀ = (β_A + α β_I / (δ_I + μ)) · (γ + μ) / ((α + δ_A + μ)(ν + γ + μ))
```

**Conjecture 15** of the paper: if *R₀ > 1*, the equilibrium with infection is globally asymptotically stable in the
interior of the set of admissible states. No further condition is named, and the signs of the rates are not stated explicitly.

## What is proved

Assumptions: *α > 0*, *δ_I + μ > 0*, no other rate is negative. This is our reading, because the paper does not state the signs explicitly. For *α = 0* and *δ_I + μ > 0*
there is no equilibrium with *I > 0*. For *δ_I + μ = 0*, and for *ν = γ = μ = 0*, the formula for *R₀* divides by zero; in the last case Lean sets *R₀*
to 0, and the second result below says nothing. So it covers all nonnegative rates for which the formula is defined and exceeds 1 and an equilibrium
with both stages of the infection can exist. Admissible states have nonnegative fractions with sum 1.

1. `SAIRS.solutions`: every admissible start has exactly one solution for *t ≥ 0*, and it stays admissible.
2. `SAIRS.conjecture15`: if *R₀ > 1*, there is exactly one admissible equilibrium with infection. It is stable: solutions that
   start close enough stay as close as one likes. Every admissible solution that starts with somebody who can still infect others
   converges to it.

"Can still infect others" means *A > 0*, or *I > 0* if *β_I > 0*. Every start in the interior is of this kind. If *β_I = 0*, people
in the second stage infect nobody, and a start with *A = 0* leads to no new infection.

If nobody ever becomes immune (*δ_A = δ_I = ν = 0*), the equilibrium has *R = 0*. It then lies on the boundary of the set of admissible states and not in
the interior. The theorem holds there too. In this case our statement
differs from the paper: its Lemma 9 places this equilibrium in the interior, and its Lemma 7 allows no equilibrium with infection on the boundary.

The statements use four functions of time and the letters of the paper. They are in
[`ChallengeSAIRS.lean`](../lean/ChallengeSAIRS.lean).

## What was known

| Case, always for *R₀ > 1* | Source |
|---|---|
| *γ = 0*, lifelong immunity | Theorem 11 of the paper; for a larger class of models also Earn and McCluskey 2025; with saturated infection rates stated by Cai and Sun 2024, whose proof we could not verify |
| *β_A = β_I* and *δ_A = δ_I* | Theorem 12 of the paper |
| *β_A < δ_I* | Theorem 14 of the paper; we could not verify how its proof applies a criterion, see below |
| *β_A = δ_A = ν = 0*, a latent period instead of a first infectious stage | Lu and Lu 2017, according to the abstract; the full text was not available to us |
| *ν = 0* and *δ_A = 0* | stated by Nyamoradi, Allali and Ahmad 2026; in our reading their printed hypotheses do not cover infection proportional to *SA* and *SI* |
| deaths from the disease and treatment in addition | Essak and Boukanjime 2023, "under certain conditions" that we do not know |
| *α > 0*, *δ_I + μ > 0*, all others *≥ 0* | **no proof and no counterexample found**; here `SAIRS.conjecture15` |

**What we could not verify in the proof of Theorem 14.** The proof uses a criterion that the paper attributes to Lu and Lu (2017). Its condition (H4),
as quoted in the paper, asks for one matrix *C(t)* that serves all starting points at once and whose row sums have negative time averages. The
proof bounds each row by a function that contains terms such as *R'/R* and *S'/S* and therefore depends on the solution. It shows
that each of these functions has a negative time average, but we do not see a common bound for all starting points. Separate negative averages of the rows do
not ensure decay in general, because different rows can be decisive at different times. A linear system that switches between two matrices shows this.
Details, in German: [`pruefungen/gegenlesen-dot-vermutung-15.md`](../pruefungen/gegenlesen-dot-vermutung-15.md).

This remark concerns the proof, not the theorem. For the rates allowed here, the statement of Theorem 14 is a special case of
`SAIRS.conjecture15`, which does not use the criterion. We found the same step in the arXiv version and in the published article. We could not read
Lu and Lu; only ChatGPT (Dot) read the parts on the criterion, for its review. No human has checked the remark, and we have not contacted the authors.

**Is it new? Unknown.** El Bechir, Mohamed and Didi call the general case open in a paper of 7 December 2026. This shows that these
authors know no solution, not that there is none. Our search ended on 23 December 2026. It did not cover MathSciNet and Google
Scholar. Two papers that may matter are known to us only from excerpts: Essak and Boukanjime (2023), and Li, Chen and Zhang (2024), who
cite the paper and treat two epidemic models that we could not identify. Cai and Sun (2024) study the same model with saturated infection
rates. In our reading, the global stability of the equilibrium with infection that they state concerns only *γ = 0*. Their Theorem 3 refers to "model (3)", the
equations with loss of immunity, and their abstract does not mention the restriction. But the section with this theorem introduces
*γ = 0* as a simplification, the proof uses the equations without loss of immunity, and the conclusion speaks of the simplified model. We could not verify that proof: a weight of the Lyapunov function depends on *I* but is
differentiated like a constant. The formula for *R₀* printed there for *γ = 0* also lacks the factor *μ/(μ + ν)*, which their general formula (Lemma 1) contains.

**Other work in Lean.** An open [pull request](https://github.com/facebookresearch/atlas-lean/pull/33137) in the project atlas-lean
formalizes the same model, with existence of solutions and the equilibria. It lists Theorems 11, 12 and 14 as goals without proof, and says that
Conjecture 15 is not one of them (seen on 23 December 2026). We did not use it.

**An example outside the three cases of the paper:** *β_A = 3*, *β_I = 5*, *α = 1*, *δ_A = 2*, *δ_I = 1*, *γ = ν = 1/10*, *μ = 1/50*, with
*R₀ = 40300/28237 ≈ 1.43*.

## How the proof works

This describes the proof in [`lean/SIRS/VaccinatedStages/`](../lean/SIRS/VaccinatedStages/). It uses other letters: *x, a, y, z* for
*S, A, I, R*; *κ, γ* for *δ_A, δ_I*; *δ* for *γ*. [`SolutionSAIRS.lean`](../lean/SolutionSAIRS.lean) translates. Here we keep the letters of the paper.

**Preparation** (`Dynamics.lean`, `Main.lean`). Solutions exist, are unique and stay admissible. If somebody can infect others at the start
in the sense above and *R₀ > 1*, *S*, *A* and *I* are positive afterwards. From some time on, *S* is below its value without infection. Deaths are added to
the rates of recovery and vaccination, and all quantities are divided by their values at the equilibrium.

**It is enough to follow *S*** (`Ratios.lean`). If *S* converges to its equilibrium value, *A* and *I* do as well. The same holds for
stability.

**Lifelong immunity, *γ = 0*** (`Lifelong.lean`). Immune people do not affect the other groups. A sum of terms *h(r) = r − 1 − ln r* in the ratios of *S*, *A*, *I*
to the equilibrium decreases.

**Fading immunity, *γ > 0*.** Now people who lose their immunity return to *S* with a delay, and this could keep a swing going. In most cases
the Lyapunov function has three parts (`Storage.lean`, `Passive.lean`):

- terms *h* for *A* and *I*;
- a function of *S* alone, chosen for each case. It may be zero;
- a quadratic form in two auxiliary quantities, which determine the deviations of the immune and of the second stage from the
  equilibrium up to terms that die out. It works like stored energy: what
  the return of the immune can feed into the swing is bounded by what was stored before. In control theory this is called
  passivity.

The derivative is an average of two expressions, one for infections from the first and one for infections from the second stage. So it
is enough that both are negative for the same function of *S*. This leaves inequalities between real numbers.

**The cases for *γ > 0*.** "Average recovery" is the rate at which infected people recover on average at the equilibrium.

| Case | Files |
|---|---|
| *δ_A ≥ δ_I*, vaccination at least as fast as the average recovery, or a further inequality between the rates | `Inequality.lean`, `EndInequality.lean`, `Fast.lean` |
| *δ_A ≥ δ_I*, otherwise. The model is rewritten as one without vaccination, and a sum of terms *h* suffices | `Slow.lean` |
| *δ_A < δ_I*, vaccination at least as fast as the average recovery. One quadratic form serves for all *R₀* | `Quick.lean`, `Disc.lean`, `QuickFast.lean` |
| *δ_A < δ_I*, vaccination slower than the average recovery. Several quadratic forms, depending on *R₀* and the rates | `QuickSlow*.lean`, `Quick.lean`, `Disc.lean` |

Some of the inequalities say that a polynomial is positive. There the proof contains the polynomial in variables in which all its
coefficients are positive, and Lean checks this. A program helped to find these forms. It is not part of the proof.

**The end** (`Time.lean`). A function that is bounded below cannot decrease forever at a fixed rate. So *S* cannot stay away from its equilibrium value
or return to a fixed distance again and again. The same Lyapunov functions give stability.

## Where the theorem stops

- One population. For several connected populations the question is not settled here.
- No deaths from the disease, no seasons, no changing behaviour, no chance.
- For *R₀ ≤ 1* only the first result holds. Nothing is said about where solutions go then, and the conjecture does not concern it. The paper treats *R₀ < 1* (Theorem 5), and *R₀ = 1* only
  without vaccination (Theorem 16).
- Nothing is said about how long the settling takes or how large the waves before are. The theorem gives no advice on any
  measure, and in particular none on vaccination.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the Lyapunov functions, the proofs on paper and in Lean, the
  literature search, the reviews and the texts.
- **Claude Opus 5.6** in a separate chat: drafts of the project rules, and proposals on goals, among them to submit this result as an entry of its own.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, supplied several papers, decided on goals
  and decides on publication. No idea for a proof came from him.

Gemini 4 Neon (Google, setting high) has read the metadata of this entry, but neither the Lean files nor the proofs nor the cited papers.
ChatGPT (OpenAI, Dot; model version not verified) has compared the statements with both versions of the paper, read the proof on paper and the route of the Lean
proof, recalculated central steps and found no error in them. It could not run Lean.

## References

- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of SAIRS epidemic models.* [arXiv:2109.05122](https://arxiv.org/abs/2109.05122), 2021; [Nonlinear Anal. Real World Appl. 65 (2022), 103501](https://doi.org/10.1016/j.nonrwa.2021.103501).
- A. A. Essak, B. Boukanjime. *Global stability of an SAIRS epidemic model with vaccinations, transient immunity and treatment.* [Nonlinear Anal. Real World Appl. (2023), 103887](https://doi.org/10.1016/j.nonrwa.2023.103887). Abstract and excerpts only.
- J. Li, Y. Chen, F. Zhang. *An improved algebraic approach to proving global stability of autonomous polynomial differential systems with applications to epidemic models.* [J. Math. Anal. Appl. (2024), 128564](https://doi.org/10.1016/j.jmaa.2024.128564). Abstract and excerpts only.
- A. J. El Bechir, Y. Mohamed, S. Didi. *Stability and Bifurcation of a SAIR Model with Case-Driven Behavior.* [Mathematics 14 (2026), 4516](https://doi.org/10.3390/math14234516). Read in parts.
- J. Cai, F. Sun. *Qualitative analysis of the SAIRS infectious disease model with saturated incidence.* [Pure Mathematics 14 (2024), 92–103](https://doi.org/10.12677/pm.2024.145165). In Chinese. Read.
- N. Nyamoradi, K. Allali, B. Ahmad. *Stability analysis of SAIR mathematical model with general incidence rates and temporary immunity.* [Comput. Methods Differ. Equ. 14 (2026), 908–918](https://doi.org/10.22034/cmde.2025.64267.2901).
- D. J. D. Earn, C. C. McCluskey. *Global stability of epidemic models with uniform susceptibility.* [PNAS 122 (2025), e2510156122](https://doi.org/10.1073/pnas.2510156122), [arXiv:2512.11003](https://arxiv.org/abs/2512.11003). Read in parts.
- G. Lu, Z. Lu. *Geometric approach to global asymptotic stability for the SEIRS models in epidemiology.* [Nonlinear Anal. Real World Appl. 36 (2017), 20–43](https://doi.org/10.1016/j.nonrwa.2016.12.005). Abstract only; ChatGPT (Dot) read the parts on the criterion in a full-text copy for its review.
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://doi.org/10.1086/283144).
