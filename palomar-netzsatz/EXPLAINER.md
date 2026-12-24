# Do epidemics in many cities settle, with two infectious stages and vaccination? In this model, yes

> Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them.

## The question

An infection has two stages, and people can infect others in both. People recover from either stage or are vaccinated, and are
then immune, for a while or for life. Many cities infect each other. Does the epidemic settle at one level in every city, or can it swing forever?

This is the multi-group SAIRS model of Ottaviano, Sensi and Sottile ([arXiv:2202.02993](https://arxiv.org/abs/2202.02993)). In each of
finitely many cities, at least one, let *S, A, I, R ≥ 0* be the fractions of people who are susceptible, in the first (asymptomatic) stage, in the second
(symptomatic) stage, and immune, with *S + A + I + R = 1*. With *F_i = Σ_j (β_A,ij A_j + β_I,ij I_j)* the equations are

    S_i' = μ_i − F_i S_i − (μ_i + ν_i) S_i + γ_i R_i
    A_i' = F_i S_i − (α_i + δ_A,i + μ_i) A_i
    I_i' = α_i A_i − (δ_I,i + μ_i) I_i
    R_i' = δ_A,i A_i + δ_I,i I_i + ν_i S_i − (γ_i + μ_i) R_i

Here *β_A* and *β_I* are the matrices of the infection rates of the two stages (from city *j* to city *i*), *α* is the rate of the step from the first to the
second stage, *δ_A* and *δ_I* are the recovery rates, *γ* is the rate at which immunity is lost, *ν* the vaccination rate, and *μ* the birth and death rate.
The groups need not be cities. They can be any groups of people that nobody leaves for another group.

## The answer

**The number *R₀*.** Count how many people in city *i* one infected person of city *j* infects over both stages, as long as nobody else
is infected and vaccination has reached its steady state. These numbers form a matrix, and *R₀* is its spectral radius. (The equations use
fractions of the population of each city. The matrix for numbers of people is diagonally similar to the one used here and has the same spectral radius.) For one city it is simply
the number of people whom one infected person infects.

- **If *R₀ ≤ 1*, the infection dies out.** There is no equilibrium with infection. The state without infection is stable, and every solution converges to it.
- **If *R₀ > 1*, it settles.** There is exactly one equilibrium with infection. In it, every city has susceptible people and
  people in both stages. It is stable, and every solution that starts with somebody who can still infect others converges to it. All other solutions
  converge to the state without infection, which is then unstable. "Can still infect others" means: *A_j > 0* in some city *j*, or *I_j > 0* in some city *j*
  with *β_I,ij > 0* for some *i*.

**What this means in the model.** Every solution converges to an equilibrium, so waves that do not die down cannot occur. With constant rates, fading immunity, vaccination and infections between
cities cannot by themselves keep waves going forever. Waves that do not die down need something outside this model and its assumptions. Candidates
are seasons, new variants, changing behaviour, chance, deaths from the disease, or immunity that lasts about equally long for almost everybody (for
the last, see Hethcote, Stech and van den Driessche 1981). The theorem does not say which of them is at
work in a real epidemic, and it does not exclude waves that die down.

**What is assumed:** no rate is negative; *α*, *δ_I + μ* and *γ + μ* are positive in every city; and an infection can get from every city to every city,
directly or through others. All rates may differ between cities. Nothing else is asked of them. In particular, immunity may last for life
where there are births, and vaccination may be as fast as one likes.

## What was known

The paper takes *α, δ_A, δ_I, γ* equal in all groups. With *R₀* as defined above, all its theorems in this table are contained here for
the rates allowed above.

| Case, for several cities | Source |
|---|---|
| *R₀ < 1*; without vaccination also *R₀ = 1* | Theorems 5 and 6 of the paper |
| *R₀ > 1*: exactly one equilibrium with infection | Theorem 9 of the paper |
| *R₀ > 1*, lifelong immunity, *γ = 0* | Theorem 14 of the paper |
| *R₀ > 1*, *δ_A = δ_I*, *ν < δ_I*, and a condition on the equilibrium | Theorem 15 of the paper |
| *R₀ > 1*, *δ_A = δ_I*, fading immunity, without these two conditions | not covered by the theorems of the paper |
| *R₀ > 1*, *δ_A ≠ δ_I*, fading immunity | called open in the paper |
| first stage not infectious, vaccination | Fan, Hao, Sun and Wei 2018, conditions unknown to us |
| first stage not infectious, no vaccination | Thieme 1983, under restrictions unknown to us |

**The printed formula for *R₀*** in the paper can differ from ours if the death rates differ between the groups. It carries the death rate *μ_i* of the infected city *i*. The next-generation matrix
*F V⁻¹* has *μ_j* of the infecting city *j*, because *V⁻¹* is multiplied from the right and its factors belong to the columns. If all death rates are equal, both
agree. A public Lean file with statements about the same model [makes the same correction](https://github.com/facebookresearch/atlas-lean/blob/78e7157566bf8bf5c48c9d3f27944e8856f940ea/WantedExt/Biology/Epidemiology/MultiGroupSAIRSGlobalStabilityWanted.lean).
We know of no human who has checked this. The arXiv version and the published article have the same formula.

**One city is included.** For one city, the assumption on the network just says *β_A + β_I > 0*, and *R₀* is the number printed in
[arXiv:2109.05122](https://arxiv.org/abs/2109.05122). The theorem then contains Conjecture 15 of that paper, for *α > 0*, *δ_I + μ > 0* and all other
rates *≥ 0*: the remaining assumptions follow from *R₀ > 1*. The starts are all those with *A > 0*, or with *I > 0* if the second stage infects.
[`EineStadt.lean.txt`](EineStadt.lean.txt) derives this from the statements of the entry; Lean accepts it, but the automatic checks do not cover this file.

**Earlier proofs for one city.** Three GitHub accounts published Lean proofs before us. The one by CaseyRDolan covers all the rates and starts above:

| Account | Date of the Lean proof (commit, UTC) | Assumptions besides *R₀ > 1* | Link |
|---|---|---|---|
| 0thomas | 15 December 2026 | all rates *≥ 0*; *α*, *δ_I + μ*, *γ + μ*, *β_A + β_I*, *δ_A + δ_I + ν* positive; start in the interior | [proof, commit 51fa2e1](https://github.com/0thomas/left-to-solve-biology/blob/51fa2e1f95d30f9e0a250075b3309c216386d4da/proofs/sairs-global-stability-conjecture.lean), [statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133) |
| bigdog69-lab | 15 December 2026 | *μ, α > 0*, all other rates *≥ 0*; start in the interior | [proof, commit 59e1e76](https://github.com/bigdog69-lab/left-to-solve-biology/blob/59e1e766efa52aaf37888f8e6986a83c40439f5a/proofs/sairs-global-stability-conjecture.lean), [statement](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989) |
| CaseyRDolan | 16 December 2026, proof on paper 15 December | *α > 0*, *δ_I + μ > 0*, all other rates *≥ 0* | [proof](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769) |

The authors describe the proofs as complete, and the other two state that they build on that of CaseyRDolan. **We have not checked them.** We read the statements
and parts of the source text, did not compile them and did not use them. Our own Lean proof is about a week later (23 December 2026).

**Earlier proofs for several groups.** Two public Lean proofs overlap with the theorem. After a change of variables it contains the second, and it covers the first only in part:

| Model | Account, date (commit, UTC) | Covered here | Not covered here |
|---|---|---|---|
| Ross-Macdonald model of malaria, humans with fading immunity and mosquitoes | bigdog69-lab, 16 December 2026, [link](https://github.com/bigdog69-lab/left-to-solve-biology/blob/a679fb5669446dd307d0e0d156aaabdb03e373df/proofs/ross-macdonald-waning-immunity-global-stability.lean) | no deaths from the disease, human population at its equilibrium size from the start, any number of mosquitoes | deaths from the disease, any other initial size of the human population |
| SIR with any number of groups and lifelong immunity, Theorem 3.3 of Guo, Li and Shuai 2006 | akiezun, 18 December 2026, [58530](https://github.com/facebookresearch/atlas-lean/pull/58530) | all rates and starts allowed there | nothing |

Both concern *R₀ > 1*. To compare, one sets *β_A = β_I* and *δ_A = δ_I* here and divides the numbers in each group by a suitable constant. For the first model we made this comparison by hand,
not in Lean. For the second, another session of the AI model derived the theorem from ours in Lean
([file](../pruefungen/code/pr-183/GuoLiShuai.lean.txt), not covered by the automatic checks). **We have not
checked these two proofs either**; we read the statements and parts of the source text, and did not use them.

**Several cities.** Apart from Theorem 15 of the paper, we found no theorem on global stability for *R₀ > 1* in SAIRS models with
vaccination and fading immunity on networks. The searches were limited. Their gaps are listed in two reports in German, on [papers](../literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md)
(ended on 23 December 2026) and on [public Lean repositories](../literatur/2026-12-24_lean-repos.md) (ended on 24 December 2026).

## How the proof works

**For *R₀ ≤ 1*** the proof assigns four numbers to every city. Two of them measure the two stages of the infection, two
measure how far the susceptible are from their level without infection. The largest of all of them falls until the state without infection is
reached, and it tends to zero.

**For *R₀ > 1*** it uses a Lyapunov function, a quantity that is smallest at the equilibrium and, from some time on, never grows along a
solution. It is a sum with one part for every city. A single part may grow because of infections from other cities, but with suitable weights
these gains cancel in the sum. In the third of the cases below, the part of a city also contains two averages over its past. Which part a city needs depends on its rates. There are four cases, and every city falls into one of them:

| Case | File in `lean/SIRS/VaccinatedNetwork/` |
|---|---|
| immunity lasts for life | `PermanentCert.lean` |
| immunity fades, *δ_A ≤ δ_I* | `LateCert.lean` |
| immunity fades, *δ_A > δ_I*, and one of two inequalities between the rates | `EarlyCert.lean` |
| immunity fades, *δ_A > δ_I*, otherwise | `RestCert.lean` |

`GeneralMain.lean` puts the parts together. A detailed account in German is in
[`verallgemeinerung/`](../verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md).

## How to check it

[`ChallengeNetworkSAIRS.lean`](../lean/ChallengeNetworkSAIRS.lean) contains the definitions and the three statements and needs only Mathlib.
[`SolutionNetworkSAIRS.lean`](../lean/SolutionNetworkSAIRS.lean) repeats them, translates them to the library `SIRS` and proves them.
`lean/scripts/check.sh` compares the two files and checks the axioms.

## Where the theorem stops

- Not contained: cities with neither births nor loss of immunity; cities where nobody reaches the second stage; networks in which
  an infection cannot get from every city to every other city.
- The model leaves out the seasons, ageing and moving from one group to another, new variants, changing behaviour, chance, deaths from the disease and vaccination of the newborn. Real epidemics can be driven by the seasons. The theorem only says that the model settles **without** them.
- Immunity in the model is complete and then lost at once, equally fast after infection and vaccination. Real protection fades gradually.
- Nothing is said about how long the settling takes or how large the waves before are. The theorem gives no advice on any measure, and in particular
  none on vaccination.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the Lyapunov functions, the proofs on paper and in Lean, the literature
  search, the reviews and the texts.
- **Claude Opus 5.6** in a separate chat: a short version of the abstract, on which the present one is based.
- **Gemini 4 Neon** (Google): comments on the title and an earlier version of the abstract. It read nothing else.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, decided on goals and decides on publication. No idea for a proof came
  from him.

- **ChatGPT (Dot)** (OpenAI, model version not verified): a reading of the three statements, their translation to the library, the way the cases of the proof are put
  together, the source in both versions, and these texts. It did not run Lean and did not recalculate the inner lemmas of the proof.
  Its [report](../pruefungen/gegenlesen-dot-netzsatz.md) is in German.

No model of another family has checked the proofs in full.

## References

- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of multi-group SAIRS epidemic models.* [arXiv:2202.02993](https://arxiv.org/abs/2202.02993); [Math. Methods Appl. Sci. (2023)](https://doi.org/10.1002/mma.9303). Read in the arXiv version; the statements used here were compared with the published article.
- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of SAIRS epidemic models.* [arXiv:2109.05122](https://arxiv.org/abs/2109.05122); [Nonlinear Anal. Real World Appl. 65 (2022), 103501](https://doi.org/10.1016/j.nonrwa.2021.103501).
- Fan, Hao, Sun, Wei. *Global stability of multi-group SEIRS epidemic models with vaccination.* [Int. J. Biomath. (2018)](https://doi.org/10.1142/S1793524518500067). Abstract only.
- H. R. Thieme. *Global asymptotic stability in epidemic models.* [Lecture Notes in Mathematics 1017 (1983), 608–615](https://doi.org/10.1007/BFb0103284). Known to us only from a review.
- Somnic, Gasparyan, Rao. *Stability analysis of a multistage compartmental model of infection.* [J. Biol. Dyn. 20 (2026), 2728357](https://doi.org/10.1080/17513758.2026.2728357). Abstract only.
- Avram, Adenane, Halanay, Horvath, Khong. [arXiv:2605.24629](https://arxiv.org/abs/2605.24629), 2026. General bilinear epidemic models; for *R₀ > 1* one class of susceptible people without return from immunity.
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40 (1981), 1–9](https://doi.org/10.1137/0140001). Not read, as reported by others.
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://doi.org/10.1086/283144).
