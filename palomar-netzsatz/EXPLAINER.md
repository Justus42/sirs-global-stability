# Do epidemics in many cities settle if the disease may kill? In this model, yes, under conditions on the cities with deaths

> Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them, or checked that the statements in Lean match this text.

## The question

An infection has two stages, and people can infect others in both. People recover from either stage or are vaccinated, and are
then immune, for a while or for life. The disease may kill. Many cities infect each other. Does the epidemic settle at one level in every city, or can it swing forever?

The model extends the multi-group SAIRS model of Ottaviano, Sensi and Sottile ([arXiv:2202.02993](https://arxiv.org/abs/2202.02993)). In each of
finitely many cities, at least one, let *S, A, I, R ≥ 0* be the numbers of people who are susceptible, in the first (asymptomatic) stage, in the second
(symptomatic) stage, and immune. With *F_i = Σ_j (β_A,ij A_j + β_I,ij I_j)* the equations are

    S_i' = μ_i (1 − p_i) − F_i S_i − (μ_i + ν_i) S_i + γ_i R_i
    A_i' = F_i S_i − (α_i + δ_A,i + μ_i + m_A,i) A_i
    I_i' = α_i A_i − (δ_I,i + μ_i + m_I,i) I_i
    R_i' = μ_i p_i + δ_A,i A_i + δ_I,i I_i + ν_i S_i − (γ_i + μ_i + m_R,i) R_i

Here *β_A* and *β_I* are the matrices of the infection rates of the two stages (from city *j* to city *i*), *α* is the rate of the step from the first to the
second stage, *δ_A* and *δ_I* are the recovery rates, *γ* is the rate at which immunity is lost, *ν* the vaccination rate of the susceptible, and *μ* the birth rate and the natural death rate.
Added to the source are the vaccinated fraction *p* of the newborn and the additional death rates *m_A*, *m_I* of the two stages and *m_R* of the immune
(who are the recovered and the vaccinated together). The rate *m_R* allows for deaths after the infection, for example from late effects; since the model does not separate the recovered from the vaccinated, it applies to both. It may be zero.

**What is counted.** The numbers are counted in units of the size that a city has if nobody dies from the additional causes. At this size births and natural deaths balance: both have the rate *μ*. People are born at a constant rate, also while the disease kills.
So a city may shrink, and a city with births may start with any size. A new infection depends on the *number* of infected people, not on their share of the present population. Without additional deaths and with
starts of size 1, the numbers are the fractions of the source. In a city without births nobody dies, and its size is always 1.
The groups need not be cities. They can be any groups of people that nobody leaves for another group.

## The answer

**The number *R₀*.** Count how many people in city *i* one infected person of city *j* infects over both stages, as long as nobody else
is infected and vaccination has reached its steady state. These numbers form a matrix, and *R₀* is its spectral radius. (The units of the cities change the matrix, but not its spectral radius.) For one city it is simply
the number of people whom one infected person infects.

- **If *R₀ ≤ 1*, there is no equilibrium with infection.** This holds in every case. The infection also dies out: the state without infection is stable, and every solution converges to it.
  This second part is not proved if in some city three things come together: the susceptible are vaccinated, immunity fades, and the immune have a higher additional death rate than the infected of one of the two stages (*m_R > m_A* or *m_R > m_I*).
- **If *R₀ > 1*, there is exactly one equilibrium with infection.** In it, every city has susceptible people and
  people in both stages. **If every city satisfies the condition below, it is stable, and every solution that starts with somebody who can still infect others converges to it.** Solutions that start with nobody who can still infect others converge to the state without infection, whether or not the cities satisfy the condition. For *R₀ > 1* this state is unstable. "Can still infect others" means: *A_j > 0* in some city *j*, or *I_j > 0* in some city *j*
  with *β_I,ij > 0* for some *i*.

**The condition on a city.** One of these holds. Different cities may satisfy different ones.

| | |
|---|---|
| (A) | Nobody dies from additional causes: *m_A = m_I = m_R = 0*. |
| (B) | People recover from the second stage, *δ_I > 0*, and either the susceptible are not vaccinated, *ν = 0* (the newborn may be), or *m_R ≤ m_A*, *m_R ≤ m_I* and one of two inequalities holds: *δ_A (α + δ_A + m_A) ≤ δ_A (δ_I + m_I) + α δ_I* or *δ_A (γ + m_R) ≤ δ_A (δ_I + m_I) + α δ_I*. |
| (C) | Immunity lasts for life, *γ = 0*. |

So, where the susceptible are vaccinated and immunity fades, the immune must have at most as high an additional death rate as the infected of each stage. If the first stage lasts on average at least as long as the second, the first inequality holds. If immunity lasts on average at least as long as the second stage, the second one holds. These durations are counted until people leave the state for any reason: the next stage, recovery, loss of immunity, or death, natural or additional. So the comparisons are *α + δ_A + m_A ≤ δ_I + m_I* and *γ + m_R ≤ δ_I + m_I*; the natural death rate *μ* is the same on both sides. Without the additional deaths the comparison can mislead: for *α = δ_A = 1*, *δ_I = 3*, *m_A = 100*, *m_I = m_R = 0* the first stage would last longer than the second, but the first inequality fails.

**What is not proved here.** Only cities in which people die from additional causes and immunity fades. There, stability and convergence for *R₀ > 1* are not proved in three cases:
nobody recovers from the second stage; the susceptible are vaccinated and the immune have a higher additional death rate than the infected of one of the two stages; the susceptible are vaccinated and both inequalities fail (then the first stage and immunity are
both shorter on average than the second stage, deaths included). In the second case not every solution need converge: `not_every_solution_converges` proves that there is a network with *R₀ > 1* in which some solution with infection converges to no state at all. In every city there that does not satisfy the condition, immunity fades, the susceptible are vaccinated and the immune, but not the infected, die from additional causes. People recover equally fast from both stages there, so the first inequality holds in every city. So the comparison of the death rates cannot simply be dropped. The proof covers only networks in which the infected have no additional deaths. What happens if the infected die from additional causes too, but the immune at a higher rate, is not proved. The network behind it has 400 cities and rates that no disease has, and the theorem does not say how many starts behave in this way. If no city is of this second kind, we know no counterexample. For the first case we know one formal proof by others in a special case, the malaria model (Bakeas, see below), which we have not checked. For *R₀ ≤ 1* only the case named above is missing.

**What this means in the model.** If every city satisfies the condition, every solution converges to an equilibrium, so waves that do not die down cannot occur. With constant rates, fading immunity, vaccination, infections between
cities and, under the condition, deaths cannot by themselves keep waves going forever. Waves that do not die down need something outside this model, its assumptions or the condition. Candidates
are seasons, new variants, changing behaviour, chance, infection by the share of infected people in a shrinking population, or immunity that lasts about equally long for almost everybody (for
the last, see Hethcote, Stech and van den Driessche 1981). The theorem does not say which of them is at
work in a real epidemic, and it does not exclude waves that die down.

**What is assumed throughout:** no rate is negative, *p ≤ 1*; *α* and *δ_I + μ* are positive in every city, so people reach the second stage and leave it by recovery or natural death (additional deaths alone are not enough); some people become susceptible in every city, *γ + μ(1 − p) > 0*, so immunity fades there or there are births of people who are not vaccinated at birth; and an infection can get from every city to every city,
directly or through others. All rates may differ between cities.

## What was known

The paper takes *α, δ_A, δ_I, γ* equal in all groups. It has no additional deaths and no vaccination of the newborn. With *R₀* as defined above, all its theorems in this table are contained here for the rates allowed above, by condition (A).

| Case, for several cities unless stated otherwise | Source |
|---|---|
| *R₀ < 1*; without vaccination also *R₀ = 1* | Theorems 5 and 6 of the paper |
| *R₀ > 1*: exactly one equilibrium with infection | Theorem 9 of the paper |
| *R₀ > 1*, lifelong immunity, *γ = 0* | Theorem 14 of the paper |
| *R₀ > 1*, *δ_A = δ_I*, *ν < δ_I*, and a condition on the equilibrium | Theorem 15 of the paper |
| *R₀ > 1*, *δ_A = δ_I*, fading immunity, without these two conditions | not covered by the theorems of the paper |
| *R₀ > 1*, *δ_A ≠ δ_I*, fading immunity | called open in the paper |
| first stage not infectious, vaccination | Fan, Hao, Sun and Wei 2018, conditions unknown to us |
| first stage not infectious, no vaccination | Thieme 1983, under restrictions unknown to us |
| first stage not infectious, diffusion, different death rates, fading immunity | Luo, Zhang, Teng and Zheng 2021: global stability for *R₀ > 1* only for permanent immunity. With temporary immunity, under conditions, extinction for *R₀ ≤ 1* (for starts in which no group has more susceptible people than without infection), and existence of an equilibrium with infection for *R₀ > 1*. Diffusion and nonlinear infection are not covered here |
| one population, first stage not infectious, fading immunity | Nakata and others 2014: global stability (abstract and excerpt only) |

With deaths from the disease we know these results, among others. All have one infectious stage or one population:

| Case | Source |
|---|---|
| one population, two stages, both kinds of vaccination, deaths, fading immunity | Essak and Boukanjime 2023, "under certain conditions" that we do not know (abstract and excerpts only) |
| one population, two stages, deaths only in the second, fading immunity (their approximation "SAIRS-FA") | Avram, Adenane and Halanay 2022: exactly one equilibrium with infection; local stability conjectured, global stability open (read in parts) |
| the same model | sntntHb, public [Lean repository](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4): local stability for *R₀ > 1*, stated by eigenvalues, **without our condition on the city**. Not checked by us |
| one population, first stage not infectious, deaths, fading immunity | Lu and Lu 2018: global stability without restrictions on immunity loss and death rate, according to the abstract. We do not know whether it is the same model; ChatGPT (Dot) reports a search excerpt with births proportional to the population, which would be a different one |
| several groups, one stage, deaths, fading immunity | Muroya, Enatsu and Kuniya 2013, Muroya and Kuniya 2014: global stability for *R₀ > 1* under extra conditions. **Contained here without these conditions**, see below |
| several groups, one stage, three death rates, fading immunity | Tang, Teng and Jiang 2015: *R₀ > 1* under an additional condition |
| several groups, one infectious stage, immunity at birth | a paper of 2014 on an MSIRS model: *R₀ > 1* under conditions that we do not know (abstract only) |
| several groups, one stage, deaths, fading immunity | Li, Wang and others 2026: *R₀ > 1* only without deaths (another form of the infection term) |

For vaccinated newborn on networks we found two preprints with another kind of coupling, neither with global stability of the equilibrium with infection when immunity fades after infection.

The results of Muroya, Enatsu and Kuniya (2013) and Muroya and Kuniya (2014) on this model follow from ours, without their extra conditions for *R₀ > 1*. We derived this in Lean, for *R₀ ≤ 1* and *R₀ > 1* and with the
threshold written as in the papers: [`Muroya.lean.txt`](Muroya.lean.txt). A further session of the AI model compared the model and the assumptions with the full texts. The recovery rates are positive there; the paper of 2013 does not
say so, but its proof divides by them. The automatic checks do not cover this file.

**The printed formula for *R₀*** in the paper can differ from ours if the death rates differ between the groups: see Lemma 2 and the formulas (6), (9) and (10) there. It carries the death rate *μ_i* of the infected city *i*. The next-generation matrix
*F V⁻¹* has *μ_j* of the infecting city *j*, because *V⁻¹* is multiplied from the right and its factors belong to the columns. If all death rates are equal, both
agree. A public Lean file with statements about the same model [makes the same correction](https://github.com/facebookresearch/atlas-lean/blob/78e7157566bf8bf5c48c9d3f27944e8856f940ea/WantedExt/Biology/Epidemiology/MultiGroupSAIRSGlobalStabilityWanted.lean).
We know of no human who has checked this. The arXiv version and the published article have the same formula.

**One city is included.** We speak here of the case without additional deaths and without vaccination of the newborn. For one city, the assumption on the network just says *β_A + β_I > 0*, and *R₀* is the number printed in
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

**Earlier proofs for several groups.** Four public Lean proofs are on models with several groups. After a change of variables, the theorem contains the statements as far as the last column says:

| Model | Account, date (commit, UTC) | Covered here |
|---|---|---|
| Ross-Macdonald model of malaria, humans with fading immunity and deaths from the disease, and mosquitoes | wzwzwz9394, 11 December 2026, [link](https://github.com/wzwzwz9394/left-to-solve-biology/blob/d8d4c93fd6b0a9f26174a928059fa356e1f55419/proofs/ross-macdonald-waning-immunity-global-stability.lean) | all rates and starts allowed there |
| the same statement | bigdog69-lab, 16 December 2026, [link](https://github.com/bigdog69-lab/left-to-solve-biology/blob/a679fb5669446dd307d0e0d156aaabdb03e373df/proofs/ross-macdonald-waning-immunity-global-stability.lean) | all rates and starts allowed there |
| the same model, also if nobody recovers or immunity lasts for life | Bakeas, 17 December 2026, [link](https://github.com/Bakeas/ross-macdonald-global-stability/tree/c357a80) | derived if people recover and immunity fades. Not covered if nobody recovers, immunity fades and people die from the disease |
| SIR with any number of groups and lifelong immunity, Theorem 3.3 of Guo, Li and Shuai 2006 | akiezun, 18 December 2026, [58530](https://github.com/facebookresearch/atlas-lean/pull/58530) | all rates and starts allowed there |

All four concern *R₀ > 1*. We derived two statements from ours in Lean, as we transcribed them: the one that wzwzwz9394 and bigdog69-lab share, and the one of akiezun. See
[`RossMacdonald.lean.txt`](RossMacdonald.lean.txt) and [`GuoLiShuai.lean.txt`](GuoLiShuai.lean.txt). These files use our own definitions. A further session of the AI model copied both statements anew from the originals and derived them from these files in Lean; that file is not included, because it contains code of others. Lean accepts these files, but the automatic checks do not cover them. **We have not
checked the four foreign proofs either**; we read the statements and parts of the source text, and did not use them.

**Several cities.** Apart from Theorem 15 of the paper, we found no theorem on global stability for *R₀ > 1* in SAIRS models with
vaccination and fading immunity on networks. The searches were limited. Their gaps are listed in reports in German: on [papers](../literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md), on [public Lean repositories](../literatur/2026-12-24_lean-repos.md), and on the [model with deaths](../literatur/2026-12-24_netz-todesfaelle.md) (all ended by 24 December 2026). The search of public Lean repositories was repeated on 25 December 2026 and found nothing further to name.

## How the proof works

**For *R₀ ≤ 1*** the proof uses a weighted sum of the infected people of all cities, plus terms that measure how far the susceptible are above their level without infection. This sum never grows.

**For *R₀ > 1*** it uses a Lyapunov function, a quantity that is smallest at the equilibrium and, from some time on, never grows along a
solution. It is a sum with one part for every city. A single part may grow because of infections from other cities, but with suitable weights
these gains cancel in the sum. Which part a city needs depends on its rates, and the condition on a city says when we have such a part. All the network has to know
about a city is written in one definition, `City.Good` in `Interface.lean`: whoever proves it for further rates extends the theorem.

Vaccination of the newborn is removed by a change of variables. So are the additional deaths of the immune, if their rate is at most that of the infected of each stage: counting the immune in
another unit turns the city into one with equations of the same form and other nonnegative rates, among them a higher natural death rate and no additional deaths of the immune. The unit of the whole city and the vaccinated fraction of the newborn change with it, and the infection rates are adapted to the new units. The proof is described in
[BEWEIS.md](../verallgemeinerung/todesfaelle-lockern-lean/BEWEIS.md); an earlier version on paper, which distributes the rates differently, is in [SATZ.md](../verallgemeinerung/todesfaelle-netz-luecken/SATZ.md), Section 3 (both in German).

The files are in `lean/SIRS/FatalNetwork/`, and `Main.lean` puts the parts together. `WiderMain.lean` adds the weaker condition on the deaths of the immune. A detailed account in German is in
`verallgemeinerung/netzsatz-todesfaelle-lean/BEWEIS.md`.

The network in which a solution never converges is in `lean/SIRS/FatalNetwork/Counterexample/`. For extreme rates its cities closely follow a simpler limit model in which a wave runs around a ring forever.
An approximate wave of the limit model, with error bounds that Lean checks, is in `lean/SIRS/Unordered/Counterexample/`; the new part derives from it a solution of the full model that never converges. A detailed account in German is in
`verallgemeinerung/todesfaelle-gegenbeispiel-lean/BEWEIS.md`.

## How to check it

[`ChallengeNetworkSAIRS.lean`](../lean/ChallengeNetworkSAIRS.lean) contains the definitions and the four statements and needs only Mathlib.
[`SolutionNetworkSAIRS.lean`](../lean/SolutionNetworkSAIRS.lean) repeats them, translates them to the library `SIRS` and proves them.
`lean/scripts/check.sh` compares the two files and checks the axioms.

## Where the theorem stops

- Not proved here: the cases named above, three for *R₀ > 1* and one for *R₀ ≤ 1*. In one of the three, convergence fails for some networks.
- Not contained: cities where nobody ever becomes susceptible again and nobody is born susceptible; cities where nobody reaches the second stage, or nobody leaves it by recovery or natural death; networks in which
  an infection cannot get from every city to every other city.
- The model leaves out the seasons, ageing and moving from one group to another, new variants, changing behaviour, and chance. Infection depends on the number of infected people. If it depends on their share of a shrinking population, the statement can fail: computations in this repository show lasting waves for extreme rates (not proved). Real epidemics can be driven by the seasons. The theorem only says that the model settles **without** them.
- Immunity in the model is complete and then lost at once, equally fast after infection and vaccination. Real protection fades gradually.
- Nothing is said about how long the settling takes or how large the waves before are. The theorem gives no advice on any measure, and in particular
  none on vaccination.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the Lyapunov functions, the proofs on paper and in Lean, the literature
  search, the reviews and the texts.
- **Claude Opus 5.6** in a separate chat: a short version of the abstract, on which the present one is based.
- **Three further sessions of Claude Opus 5.6**, which took no part in the writing: one reviewed the main theorem in the library
  ([report](../pruefungen/pr-196.md), in German), one the network in which a solution never converges ([report](../pruefungen/pr-232.md), in German), the third the statements of this entry, their translation to the library, the comparison files and these texts
  ([report](../pruefungen/netzsatz-eintrag-fassung-2.md), in German).
- **A further session of Claude Opus 5.6**, which took no part in the writing: a check of the weaker condition on the deaths of the immune, as a statement, not of its proof
  ([report](../pruefungen/pr-252-aussage/BERICHT.md), in German).
- **Another session of Claude Opus 5.6**, which took no part in the writing: a review of the proof of this weaker condition ([report](../pruefungen/pr-252.md), in German).
- **A model run by Antigravity** (Gemini 4 Helium according to Justus Jeserigk; the report does not name it): a derivation by hand and by computation of the change of variables behind this condition, not of the Lean proof
  ([report](../pruefungen/gegenlesen-antigravity-umrechnung.md), in German).
- **Gemini 4 Neon** (Google): comments on the title and on two versions of the abstract, the second one with deaths, both before the fourth theorem was added, and later on the present short abstract with its German translation. The wording was changed after that. It read nothing else.
- **ChatGPT (Dot)** (OpenAI, model version not verified): for this version, before the fourth theorem was added, a reading of the title and the abstract, compared with the statement of the main theorem in the library, without running Lean. For the earlier version without deaths, a reading of the three statements, their translation to the library, the way the cases of the proof are put
  together, the source in both versions, and these texts. It did not run Lean and did not recalculate the inner lemmas of the proof.
  Its [report](../pruefungen/gegenlesen-dot-netzsatz.md) is in German. On 25 December it read the statements in Lean without proofs, the metadata and this text in full at commit eb08e5d, before the latest changes of wording,
  and derived the change of variables for the deaths of the immune by itself, again without running Lean and without checking the proofs ([summary](../pruefungen/gegenlesen-dot-netzsatz-2.md), in German).
- **Justus Jeserigk**, a physician and not a mathematician, started the project, decided on goals and decides on publication. No idea for a proof came
  from him.

The first readings by Gemini 4 Neon and ChatGPT, the review of the main theorem and the review of the network in which a solution never converges are older than the weaker condition on the deaths of the immune and the present short abstract.
No model of another family has checked the proofs in full.

## References

- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of multi-group SAIRS epidemic models.* [arXiv:2202.02993](https://arxiv.org/abs/2202.02993); [Math. Methods Appl. Sci. (2023)](https://doi.org/10.1002/mma.9303). Read in the arXiv version; the statements used here were compared with the published article.
- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of SAIRS epidemic models.* [arXiv:2109.05122](https://arxiv.org/abs/2109.05122); [Nonlinear Anal. Real World Appl. 65 (2022), 103501](https://doi.org/10.1016/j.nonrwa.2021.103501).
- A. A. Essak, B. Boukanjime. *Global stability of an SAIRS epidemic model with vaccinations, transient immunity and treatment.* [Nonlinear Anal. Real World Appl. (2023)](https://doi.org/10.1016/j.nonrwa.2023.103887). Abstract and excerpts only.
- Y. Muroya, Y. Enatsu, T. Kuniya. *Global stability for a multi-group SIRS epidemic model with varying population sizes.* [Nonlinear Anal. Real World Appl. (2013)](https://doi.org/10.1016/j.nonrwa.2012.11.005). Read in full in the authors' version.
- Y. Muroya, T. Kuniya. *Further stability analysis for a multi-group SIRS epidemic model with varying total population size.* [Appl. Math. Lett. 38 (2014), 73–78](https://doi.org/10.1016/j.aml.2014.07.005). Read in full.
- Q. Tang, Z. Teng, H. Jiang. *Global behaviors for a class of multi-group SIRS epidemic models with nonlinear incidence rate.* [Taiwanese J. Math. 19 (2015), 1509–1532](https://doi.org/10.11650/tjm.19.2015.4205). Read in full.
- Y. Luo, L. Zhang, Z. Teng, T. Zheng. *Analysis of a general multi-group reaction–diffusion epidemic model with nonlinear incidence and temporary acquired immunity.* [Math. Comput. Simul. 182 (2021), 428–455](https://doi.org/10.1016/j.matcom.2020.11.002). Read in full, proofs not recalculated.
- Z.-G. Wang, X.-M. Fan, F.-Q. Jiang, Q. Li. *Dynamics of deterministic and stochastic multi-group MSIRS epidemic models with varying total population size.* [Adv. Difference Equ. (2014)](https://doi.org/10.1186/1687-1847-2014-270). Abstract only.
- Y. Nakata, Y. Enatsu, H. Inaba, T. Kuniya, Y. Muroya, Y. Takeuchi. *Stability of epidemic models with waning immunity.* [SUT J. Math. 50 (2014), 205–245](https://doi.org/10.55937/sut/1424972727), on SEIRS models. Abstract and excerpt only.
- Djaoue, Richard, Perasso, Damakoa. [arXiv:2603.15201](https://arxiv.org/abs/2603.15201), 2026. Source of the malaria problem. For fading immunity and deaths it supports global stability for *R₀ > 1* only by simulations. Read in parts.
- G. Lu, Z.-Y. Lu. *Geometric approach to global asymptotic stability for the SEIRS models in epidemiology.* [Nonlinear Anal. Real World Appl. 36 (2017), 20–43](https://doi.org/10.1016/j.nonrwa.2016.12.005). Abstract only; ChatGPT (Dot) read parts of the full text for another review.
- G. Lu, Z.-Y. Lu. *Global asymptotic stability for the SEIRS models with varying total population size.* [Math. Biosci. 296 (2018), 17–25](https://doi.org/10.1016/j.mbs.2017.11.010). Abstract only.
- F. Avram, R. Adenane, A. Halanay. *New results and open questions for SIR-PH epidemic models …* [arXiv:2205.03700](https://arxiv.org/abs/2205.03700), [Symmetry 14 (2022), 995](https://doi.org/10.3390/sym14050995). Read in parts.
- S. Li, Y. Wang and others. *Analysis of a multigroup SIRS model with structured mixing and disease-induced mortality factor.* [J. Appl. Math. Comput. 72 (2026), 212](https://doi.org/10.1007/s12190-026-02864-2).
- Fan, Hao, Sun, Wei. *Global stability of multi-group SEIRS epidemic models with vaccination.* [Int. J. Biomath. (2018)](https://doi.org/10.1142/S1793524518500067). Abstract only.
- H. R. Thieme. *Global asymptotic stability in epidemic models.* [Lecture Notes in Mathematics 1017 (1983), 608–615](https://doi.org/10.1007/BFb0103284). Known to us only from a review.
- Somnic, Gasparyan, Rao. *Stability analysis of a multistage compartmental model of infection.* [J. Biol. Dyn. 20 (2026), 2728357](https://doi.org/10.1080/17513758.2026.2728357). Abstract only.
- Avram, Adenane, Halanay, Horvath, Khong. [arXiv:2605.24629](https://arxiv.org/abs/2605.24629), 2026; also [Math. Biosci. Eng. 23 (2026), 2720–2770](https://doi.org/10.3934/mbe.2026098), not compared. General bilinear epidemic models; for *R₀ > 1* one class of susceptible people without return from immunity.
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40 (1981), 1–9](https://doi.org/10.1137/0140001). Not read, as reported by others.
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://doi.org/10.1086/283144).
