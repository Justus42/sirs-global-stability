# Does an infection always settle at the same level? In a model with age: yes if immunity is short, otherwise not always

> Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them, or checked that the statements in Lean match this text.

![Left: two populations with the same rates. One starts with 1 in 100 people infected and tends to 4 in 100, the other starts with 20 in 100 and tends to 74 in 100. Right: infected people by age at both levels.](figure/two-populations.png)

*Two populations with the same artificial rates. At the start nobody is immune, and at every age the same part of the people is infected: 1 or 20 in 100. In the computation the outcome switches just below 3 in 100; this number belongs to this example only. Left: the course over time. Right: who is infected at the two levels. All curves are computed, not proved. What Lean proves is said below.*

## The question

Some infections can be caught again and again, because protection fades after a while. If such an infection spreads, one expects it to settle at a fixed level at some point. But is it always **the same** level, however it began?

This is hard if age matters: for how easily people are infected, how fast they recover, how long protection lasts, and how strongly they infect others. For such a model Okuwa, Inaba and Kuniya ([2019](https://doi.org/10.3934/mbe.2019304)) left open whether there is only one level.

## The answer

**Yes, if protection is short.** Suppose the infection can spread (*R₀ > 1*), and at every age protection lasts on average at most twice as long as the infection. Then the model has exactly one level, and it is approached from every start with infected people, that is, with a positive total number of them. This is proved in Lean. ("At every age" compares the rates of that age: how long the infection and the protection would last if a person kept these rates. Almost every age is enough, and an age at which nobody recovers and nobody loses protection does no harm. The same is meant below.)

**Otherwise not always.** The figure shows an example in which history decides: one population ends at 4 in 100 infected, the other at 74 in 100. Both levels are stable: after a small disturbance the infection returns to the same level. That this example has two stable levels is proved in Lean. The numbers 4 and 74 and the way there are computed.

**How exact is the 2?** What counts is how many mean durations of protection fit into a life. The 2 is sharp if this number may be as large as one likes: then for every factor above 2 there is an example with at least three levels. This is proved in Lean. It also holds for a fixed life span, as long as protection may be as short as one likes; this follows by changing the unit of time, by hand, not in Lean. If the life span and the duration of protection are both fixed, the limit may be higher; that is open. If a life contains only a few durations of protection, it is higher according to computations. Above the limit there **can** be several levels, there need not be. And this theorem does not say whether they are stable.

**If the infection is short and protection lasts long,** as is usual for respiratory infections, the condition with the 2 fails. Something can still be said. Suppose that at every age the infection lasts on average at most 14 days and protection at least half a year. Then there is **at most one low level**: at most one at which, at every age, susceptible people would be infected at most 13 times a year. If transmission is weak and *R₀ > 1*, there is exactly one level. Both are proved in Lean, for the same model with separable mixing. Several levels would thus need a very high pressure of infection in at least all but one of them. Whether the infection settles at the low level, the theorems do not say.

"Weak" is meant like this. Even if all people were infected at the same time, susceptible people would, at almost every age, be infected at a rate of at most 1.5 times the slowest recovery rate. "*R₀* at most 1.5" alone does not suffice if rates depend on age; this is a calculation by hand, not in Lean.

## Why history can matter

In the example only two age groups infect others: people from 44 on strongly, people aged 22 weakly. All other infected people, children included, infect nobody here. This is artificial too. What decides is how many people from 44 on are infected, and that depends on what happened much earlier in life:

- **Those who are spared up to the age of 20** are almost certainly infected at 21, because in that year people are extremely susceptible. At 23 they recover, stay protected for the rest of their lives, and infect nobody from 44 on.
- **Those who are infected before 20** recover at 20 and are protected just at 21. At 22 they lose protection, and as adults they can be infected again. This second infection stays, and they infect others from 44 on.

The ages are simplified: these steps happen within the year that begins with the age named, with few exceptions.

If few people are infected, few children are. Then there are hardly any infectious older people later, and it stays at few. If many are infected, almost all children are, later almost all older people are infectious, and it stays at many. Each level maintains itself. The infection does not vanish at the low level either, because *R₀* is far above 1: if it becomes very rare, it grows again.

## The model and the theorems

The model is system (2.1) of the paper. *S, I, R* are the densities of susceptible, infected and immune people of age *a* at time *t*:

    (∂/∂t + ∂/∂a) S = −(μ(a) + λ(t,a)) S + δ(a) R
    (∂/∂t + ∂/∂a) I = λ(t,a) S − (μ(a) + γ(a)) I
    (∂/∂t + ∂/∂a) R = γ(a) I − (μ(a) + δ(a)) R
    λ(t,a) = ∫ β(a,σ) I(t,σ) dσ,   S(t,0) = ∫ m (S + I + R) da,   I(t,0) = R(t,0) = 0

Ages run from 0 to a maximal age *ω*. *μ* is the death rate, *m* the birth rate, *γ* the recovery rate, *δ* the rate at which immunity is lost. Nobody dies from the disease, everybody is born susceptible, and the size and age distribution of the population do not change. The assumptions are those of the paper (section 2 and Assumption 3.3; among others, the oldest people can infect people of every age), and mixing is separable (Assumption 3.8): *β(a,σ) = β₁(a) β₂(σ)*, the susceptibility of the one times the infectiousness of the other. *R₀* is the spectral radius of the next generation operator (3.14). A "level" above is an equilibrium with infection.

| Theorem in [`ChallengeAgeSIRS.lean`](../lean/ChallengeAgeSIRS.lean) | What it says |
|---|---|
| `exactly_one_equilibrium` | Let *γ ≤ 2δ* at almost every age. For *R₀ > 1* there is exactly one equilibrium with infection, for *R₀ ≤ 1* none |
| `every_start_settles` | If also *R₀ > 1*: every start with a positive total number of infected people has exactly one solution, and it tends to this equilibrium, uniformly in age |
| `factor_two_is_sharp` | For every *c > 2*, every *δ > 0* and every number of births per unit of time there are rates with *γ = cδ* at every age, *R₀ > 1* and at least three equilibria with infection. The maximal age and the other rates may depend on these numbers |
| `unique_iff_factor_le_two` | "Under the assumptions above, with *γ ≤ cδ* at almost every age and *R₀ > 1*, there is never more than one equilibrium with infection" is true exactly if *c ≤ 2*. Equilibria are meant here in the stricter sense, with at most finitely many ages exempt from the equations |
| `two_stable_levels` | The example of the figure: *ω = 70*, *14.5 < R₀ < 14.6*, two stable equilibria with infection. Each attracts every solution that at some time is near it, or whose level of infection stays in a fixed window around it for 70 years |
| `level_between` | A third equilibrium lies between the two |
| `starts_near_the_levels` | From every start near one of the two there is exactly one solution, and it tends to that equilibrium. These are the same two equilibria as in `two_stable_levels`: each window contains only one. This follows from `two_stable_levels`, but is not a statement of its own |
| `at_most_one_low_level` | Let *γ ≥ γ₀* and *δ ≤ δ₀* at almost every age, with *δ₀ ≤ γ₀*. Then there is at most one equilibrium with infection whose force of infection *λ* is at most *(√γ₀ − √δ₀)²* at almost every age |
| `low_level_in_numbers` | The same for rates per year with *γ ≥ 365/14* and *δ ≤ 2*, that is, 14 days and half a year: at most one with *λ ≤ 13* at almost every age |
| `exactly_one_if_transmission_is_weak` | Let *γ ≥ γ₀ ≥ 365/14* and *δ ≤ 2* at almost every age, and *R₀ > 1*. If *λ* would be at most *1.5 γ₀* at almost every age even if everybody were infected, there is exactly one equilibrium with infection |

"Near" means: at every age *S*, *I* and *R* each differ by at most 1/1100 (low level) or 1/7 (high level) of the people of this age; for `starts_near_the_levels` by at most some fixed part that is smaller than this, the same for all ages. The level of infection is the number of infected people, weighted with their infectiousness; the windows are [1/50, 1/20] and [3, 5].

## What is proved and what is only computed

| Statement | Status |
|---|---|
| Exactly one level if *R₀ > 1* and protection lasts at most twice as long as the infection | proved in Lean |
| Under the same conditions it is approached from every start with infected people | proved in Lean |
| In the example of the figure: two stable levels, and a third between them | proved in Lean |
| Whoever is near enough to one of the two levels tends to it | proved in Lean |
| The 2 is sharp if arbitrarily many durations of protection may fit into a life | proved in Lean |
| The same for a fixed life span, if protection may be arbitrarily short | derived by hand from the theorem in Lean |
| At most one low level if the infection lasts at most 14 days and protection at least half a year | proved in Lean |
| Exactly one level if moreover *R₀ > 1* and transmission is weak | proved in Lean |
| A bound for *R₀* alone would not suffice there | calculated by hand |
| The limit is higher if a life contains only a few durations of protection | open, only computed |
| The curves in the figure, the numbers 4 and 74 in 100 | only computed |
| From 1 in 100 it goes to the low level, from 20 in 100 to the high one, with the switch just below 3 in 100 | only computed |

**The circles in the figure** mark when, according to the computation, the level of infection has been in the fixed window for 70 years: from year 168 on for the low level, from year 143 on for the high one. If the computation is right up to there, the rest follows from the theorem.

## What was known

| Statement | Source |
|---|---|
| Existence of an equilibrium with infection for *R₀ > 1*, none for *R₀ ≤ 1* | Theorem 3.7 of the paper |
| Exactly one solution for every start | Proposition 2.2 of the paper; for continuous rates in a broader model El-Doma 2006, Theorem 2 |
| Uniqueness for lifelong immunity | El-Doma 2006, p. 53; Franceschetti, Pugliese and Breda 2012 for SIR with separable mixing |
| Uniqueness with fading immunity | called an open problem by El-Doma 2006, p. 58, in a broader model, and left open in section 8 of the paper |
| A unique equilibrium with infection for *R₀ > 1* in "a new age-structured SIRS endemic model" | Khan and Zaman 2018, **not read in full** |
| An equilibrium with infection above the threshold in an age-structured SIRS model with vaccination | Gupur and Li 2004, **not read in full** |
| Several equilibria with infection: SIR with mixing that is not separable | Franceschetti, Pugliese and Breda 2012 |
| The same with separable mixing, but with deaths from the disease and without recovery | Breda and Visetti 2012 |
| Several equilibria for *R₀ < 1*, separable mixing, no deaths from the disease, but lasting partial protection instead of loss of immunity, under a condition on the rates | Cai, Lei and Wang 2025 |
| Two stable levels in a malaria model with age, found numerically for some parameters, not the best-fitting ones | Griffin 2016 |
| An unstable equilibrium with infection, separable mixing, lifelong immunity | Thieme 1991 (abstract only) |
| With age groups, the equilibrium "could be unstable for unusual or asymmetric choices" of the contact rates, without an example | Hethcote 2000, p. 637 |

We have not checked the proofs of others. **Khan and Zaman 2018 and Gupur and Li 2004 we know only from their abstracts**; the full texts were not available to us. If the model of Khan and Zaman contained the one here, their uniqueness would contradict our examples. The abstract says that people become susceptible again "after a fixed period of time", which would be another model, but we cannot tell.

Breda and Visetti call it well known (p. 25 of the arXiv version) that the equilibrium is unique if the population size is fixed and mixing is of the separable kind. Taken literally, this contradicts our examples. We suppose that models without loss of immunity and without reinfection of recovered people are meant; the two papers cited there were not read.

We found no earlier source for the condition *γ ≤ 2δ*, for its sharpness, or for several equilibria in exactly this model. **This does not show that there is none.** The searches were limited; gaps are listed in a [report in German](../literatur/2026-12-25_alter-sirs-neuheit.md).

On the low level: for levels close to zero, uniqueness can be read off from the proof of the forward bifurcation at *R₀ = 1* in Okuwa, Inaba and Kuniya (2019, Proposition 3.9). They do not state it and give no bound. We did not find an explicit bound of this kind in a limited search. Several papers on age-structured SIRS and SEIRS models were available to us only as abstracts or not at all ([report](../literatur/2026-12-26_kurze-infektion-neuheit.md), in German).

In a limited search of public Lean repositories on 26 December 2026 we found no Lean proof of these theorems ([report](../literatur/2026-12-26_alter-lean-repos.md), in German). Lean work by others on epidemic models with age exists: [facebookresearch/atlas-lean](https://github.com/facebookresearch/atlas-lean) contains a proof that the equilibria with infection of a model with quarantine, separable mixing and lifelong immunity (Kumar and Abbas 2020, [arXiv:2012.10068](https://arxiv.org/abs/2012.10068)) are the solutions of one scalar equation, and definitions with unproved target statements for the malaria model of Djaoué and others. We have read these statements, but not checked the proofs.

## How the proofs work

**One level.** Divide by the population and follow one birth cohort. The core is a comparison: if the force of infection rises by some percentage, the infected part of a cohort with *γ ≤ 2δ* rises by a smaller percentage at every age. An equilibrium is a force of infection that reproduces itself. Two different ones would contradict the comparison.

**Every start settles.** The same comparison, applied over the last life span, shows that the logarithmic distance of the force of infection from its equilibrium value is smaller than its maximum over the last *ω* units of time. A compactness argument (Arzelà and Ascoli) then gives convergence.

**The factor 2.** Take two cohorts, one under twice the force of infection of the other. The force is moderate at first, then very large for a short time, then almost zero. The memory of the doubling decays like *e^(−γt)*, and a counteracting effect of the last infections like *e^(−2δt)*. For *γ > 2δ* the second one wins after a long time, and at old age the cohort under twice the force has more than twice as many infected people. If only these old people infect others, a suitable infectiousness gives three equilibria.

**Two levels.** In the example the rates are constant on seven age intervals. Explicit bounds for one life, and for the difference of two lives, show that each of the two windows is mapped into itself and that distances shrink there.

**At most one low level.** Again two cohorts, one under *k* times the force of infection of the other. If recovery is much faster than the loss of immunity and the larger force is at most *(√γ₀ − √δ₀)²*, the infected part under the larger force is less than *k* times as large at every age. So two different levels below the bound would contradict each other. If transmission is weak, no level can lie above the bound.

Accounts in German, each with its Lean files: [one level](../verallgemeinerung/altersstruktur-eindeutig-lean/BEWEIS.md), [every solution settles](../verallgemeinerung/altersstruktur-einpendeln-lean/BEWEIS.md), [solutions for given starts](../verallgemeinerung/altersstruktur-existenz-lean/BEWEIS.md), [the factor 2](../verallgemeinerung/altersstruktur-grenze-2-lean/BEWEIS.md), [two levels](../verallgemeinerung/altersstruktur-zwei-niveaus-lean/BEWEIS.md), [at most one low level](../verallgemeinerung/altersstruktur-kurze-infektion-lean/BEWEIS.md), where section 4 is about *R₀*. The change of the unit of time is in section 4 of [this report](../pruefungen/altersstruktur-grenze-2-lean-aussage/BERICHT.md), the computations for short lives are in [this one](../verallgemeinerung/altersstruktur-staedte/BERICHT.md).

## How to check it

[`ChallengeAgeSIRS.lean`](../lean/ChallengeAgeSIRS.lean) contains the definitions and the ten statements and needs only Mathlib.
[`SolutionAgeSIRS.lean`](../lean/SolutionAgeSIRS.lean) repeats them, translates them to the library `SIRS` and proves them.
`lean/scripts/check.sh` compares the two files and checks the axioms. The figure is drawn by [`figure_en.py`](figure/figure_en.py), which uses the program of the [German original](../verallgemeinerung/altersstruktur-erklaerung/ERKLAERUNG.md).

## Where the theorems stop

- **The rates of the examples are artificial.** In the example of the figure susceptibility jumps from one age interval to the next by a factor of at least 5 million, some infections last for decades, and *R₀* is about 14.5. The example shows what is possible in the model, not what happens in a real disease. It justifies no measure.
- **The condition with the 2 does not fit respiratory infections.** There protection usually lasts much longer than twice the infection ([numbers and sources](../verallgemeinerung/altersstruktur-realismus/BERICHT.md), section 3, in German). The theorems on the low level are meant for such durations, but 14 days and half a year are assumptions for every age, not measured values.
- **The bound of 13 infections per year is not a limit of what is possible.** Without any differences by age, with exactly 14 days and half a year, the usual level already lies above it from *R₀* about 8 on (calculated by hand, for a long life). The theorem says nothing about levels above the bound.
- **The model is simple:** one population of constant size, no deaths from the disease, no seasons, no chance, and who infects whom depends only on the susceptibility of the one and the infectiousness of the other.
- Not proved: the exact number of levels in the examples, how long the settling takes, what happens to starts far from both levels, what happens over time for *R₀ ≤ 1*, what happens if the rates of the example are changed, and whether the infection settles at the low level.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the examples, the proofs on paper and in Lean, the literature search, the reviews, the figure and the texts.
- **Claude Opus 5.6** in a separate chat: the idea of an example with several equilibria, with five age stages. The sessions simplified it.
- **Further sessions of Claude Opus 5.6**, which took no part in the proof they reviewed: reports on [one level and convergence](../pruefungen/pr-273.md), [two levels](../pruefungen/pr-289.md), [given starts](../pruefungen/pr-290.md), [starts near the levels](../pruefungen/pr-300.md), [the factor 2](../pruefungen/pr-316.md) and [the low level](../pruefungen/pr-350.md), and on the [German text and figure](../pruefungen/pr-312.md) with its [last changes](../pruefungen/pr-322.md). One more session read [the files of this entry and this text](../pruefungen/pr-324.md) before the theorems on the low level were added, and later [this addition](../pruefungen/eintrag-alter-punkt-4.md); the errors it found in the text were corrected. All in German.
- **A model run by Antigravity** (Gemini 4 Helium, high, according to Justus Jeserigk; the report does not name it): a reading of the written proof on the two levels and of the statements of uniqueness and convergence in Lean, not of proofs in Lean ([report](../pruefungen/gegenlesen-antigravity-alter.md), in German). A second reading, also with Gemini 4 Helium (high) according to him and not named in the report, covered the statements except the three on the low level, this text and parts of the proofs on the factor 2 and on the two levels, partly recalculated. It did not run Lean and did not check the proofs of uniqueness, convergence and existence. It found no error in the statements and small inaccuracies in the texts, which were corrected where they were justified ([report](../pruefungen/gegenlesen-antigravity-eintrag-alter.md), in German). A third reading, again with Gemini 4 Helium (high) according to him and not named in the report, covered the three theorems on the low level, this text and the proofs written for these theorems, partly recalculated. It did not run Lean and read the older proofs on which they build only in part. It found no error in the theorems and their proofs. One explanation in this text, of "weak" transmission, asked for less than the theorem does and was corrected; smaller remarks are left as they are and can be read in the [report](../pruefungen/gegenlesen-antigravity-eintrag-alter-punkt-4.md), in German.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, decided on goals and decides on publication. No idea for a proof came from him.

No model of another family has checked the proofs in full.

## References

- K. Okuwa, H. Inaba, T. Kuniya. *Mathematical analysis for an age-structured SIRS epidemic model.* [Math. Biosci. Eng. 16(5) (2019), 6071–6102](https://doi.org/10.3934/mbe.2019304). Read in full.
- M. El-Doma. *Analysis of an SIRS Age-Structured Epidemic Model with Vaccination and Vertical Transmission of Disease.* [Appl. Appl. Math. 1(1) (2006), 36–61](https://digitalcommons.pvamu.edu/aam/vol1/iss1/4). Read in full.
- H. W. Hethcote. *The Mathematics of Infectious Diseases.* [SIAM Rev. 42(4) (2000), 599–653](https://doi.org/10.1137/S0036144500371907). Relevant pages read.
- A. Khan, G. Zaman. *Asymptotic Behavior of an Age-Structured SIRS Endemic Model.* [Appl. Comput. Math. 17(2) (2018), 185–204](http://acmij.az/view.php?id=475&lang=en&menu=journal). Abstract only.
- G. Gupur, X.-Z. Li. *Global stability of an age-structured SIRS epidemic model with vaccination.* [Discrete Contin. Dyn. Syst. Ser. B 4(3) (2004), 643–652](https://doi.org/10.3934/dcdsb.2004.4.643). Abstract only.
- A. Franceschetti, A. Pugliese, D. Breda. *Multiple endemic states in age-structured SIR epidemic models.* [Math. Biosci. Eng. 9(3) (2012), 577–599](https://doi.org/10.3934/mbe.2012.9.577). Read.
- D. Breda, D. Visetti. *Existence, multiplicity and stability of endemic states for an age-structured S–I epidemic model.* [Math. Biosci. 235 (2012), 19–31](https://doi.org/10.1016/j.mbs.2011.10.004), [arXiv:0806.3424](https://arxiv.org/abs/0806.3424). Read in parts.
- L. Cai, M. Lei, J. Wang. *Backward Bifurcation of an Age-Structured Epidemic Model with Partial Immunity.* [Int. J. Bifurcation Chaos 35(8) (2025), 2550095](https://doi.org/10.1142/S0218127425500956), [free version](https://par.nsf.gov/servlets/purl/10628377). Relevant parts read.
- J. T. Griffin. *Is a reproduction number of one a threshold for Plasmodium falciparum malaria elimination?* [Malar. J. 15 (2016), 389](https://doi.org/10.1186/s12936-016-1437-9). Read.
- H. R. Thieme. *Stability Change of the Endemic Equilibrium in Age-Structured Models for the Spread of S–I–R Type Infectious Diseases.* [Lect. Notes Biomath. 92 (1991), 139–158](https://doi.org/10.1007/978-3-642-45692-3_10). Abstract only.
- S. Djaoué, I. Damakoa, A. Perasso, Q. Richard. *Global stability in an age-structured SIRS malaria transmission model.* [Nonlinear Anal. Real World Appl. 94 (2027), 104716](https://doi.org/10.1016/j.nonrwa.2026.104716), [arXiv:2603.15201](https://arxiv.org/abs/2603.15201), there with the authors in another order. A related model with mosquitoes, read in parts.
- M. Kumar, S. Abbas. *Analysis of steady state solutions to an age structured SEQIR model with optimal vaccination.* [arXiv:2012.10068](https://arxiv.org/abs/2012.10068) (2020). Known to us only through the Lean files named above.
