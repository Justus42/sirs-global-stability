# When does an infection with waning immunity settle?

> Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them, or checked that the statements in Lean match this text.
> Authors and reviewers are the same AI model in separate sessions.

![Left: three courses of infectivity with the same R0, one highest on the day of the infection and fading, one between days 3 and 10, one between days 14 and 28. Right: the new infections over eight years. All three start with large waves, which become smaller and end at the same level of 1.78 new infections per 1000 people and day.](figure/three-courses.png)

*One closed population, R₀ = 3, the infection phase lasts 10 days on average and the phase after it one year. At the start 1 in 1000 people has just been infected. Only the timing of infectiousness differs. All curves are computed, not proved, and the numbers belong to this example. What Lean proves is said below.*

## The question

Some infections can be caught again and again, because protection ends after a while. Such an infection often comes in waves at first. Do the waves die out until it stays at a fixed level? Or can they go on forever, without seasons or new variants?

One might suspect the timing. If people become infectious only after two weeks, new infections answer late to what happened before, and late answers can cause swings.

## The answer

**In the ordinary SIRS model the timing of infectiousness alone cannot keep waves going forever.** If the infection can spread (*R₀ > 1*), there is exactly one level with infection, and it is approached from every start in which the infected can still infect others. This holds however long the infection and the protection last on average, and whenever people are infectious: early, late, or in several bouts. It also holds in a network of cities with different rates. This is proved in Lean.

"Ordinary" refers to protection. After an infection a person passes through two phases and cannot be infected in either of them. Each phase ends at a constant rate, so that its length is random. After the second one the person is fully susceptible again. In the textbook model people are infectious in the first phase and immune in the second. Here they may be infectious at any time, as long as they are still protected themselves.

**This depends on the kind of protection.** If everybody becomes susceptible again after exactly the same time, the equilibrium can be unstable. Diekmann and Montijn (1982) determined when this happens; that fixed times can cause oscillations was known since Hethcote, Stech and van den Driessche (1981).

<!-- LÜCKE, ZWEITER TEIL: Hier kommt ein Gegenbeispiel bei fester Schutzdauer hinein, sobald es in Lean bewiesen und geprüft ist. Vorher nicht einreichen oder diesen Kommentar samt den Hinweisen in CHECKLISTE.md entfernen. -->

## What it means, and what it does not

- **Within the model:** if waves of an infection never die out, the timing of infectiousness is not a sufficient explanation. Something must be at work that this model leaves out, such as seasons, new variants, or another kind of protection.
- **For real diseases nothing follows.** The time that people are protected is not known to follow this simple rule, and real protection usually fades gradually instead of ending at one moment.
- **"Settles" says nothing about time.** In the figure it takes several years, and the waves on the way are far higher than the final level. The theorems do not say how long it takes.
- **The level itself need not be low.** For one population it is *(1 − 1/R₀)/T* new infections per person and unit of time, where *T* is the mean time from the infection to the end of protection or death.

## The model and the theorems

*y* and *z* are the fractions of the population in the two phases, *1 − y − z* is the susceptible fraction, *F* the force of infection:

    y' = (1 − y − z) F − (c + m) y
    z' = c y − (d + m) z
    F(t) = F₀(t) + ∫₀ᵗ e^(−m(t−s)) λ(t−s) (1 − y(s) − z(s)) F(s) ds

*c* and *d* are the rates at which the two phases end, both positive. *m ≥ 0* is the death rate, the same for all; every death is replaced by a susceptible newborn, and *m = 0* is a closed population. *λ(a)* is the mean infectivity of a person at time *a* after the infection. It has to be measurable, not negative, and at most a constant times the probability of being still protected at time *a*. *F₀* is the influence of those infected before time 0; it has to be measurable, not negative, bounded and integrable and to tend to 0. *R₀ = ∫₀^∞ e^(−ma) λ(a) da*.

In a network every city *i* has its own *cᵢ, dᵢ, mᵢ*, and *λᵢⱼ(a)* is the infectivity of a person of city *j* towards city *i*. The network is irreducible: the infection can get from every city to every city, perhaps through others. *R₀* is the spectral radius of the matrix with the entries *∫₀^∞ e^(−mⱼa) λᵢⱼ(a) da*. A "level" is an equilibrium with infection.

| Theorem in [`ChallengeWaningSIRS.lean`](../lean/ChallengeWaningSIRS.lean) | What it says |
|---|---|
| `exactly_one_course` | One population: every start has exactly one solution for all times *t ≥ 0*, and nothing in it is ever negative. *R₀* may have any value |
| `exactly_one_level` | For *R₀ > 1* there is exactly one equilibrium with infection. The susceptible fraction there is *1/R₀* |
| `always_settles` | For *R₀ > 1* every solution tends to this equilibrium, unless *F₀* is zero at almost every time. In that case there are no infections after time 0 |
| `network_exactly_one_course` | Networks: every start has exactly one solution. The network need not be irreducible |
| `network_exactly_one_level` | For an irreducible network with *R₀ > 1* there is exactly one equilibrium with infection, and the infection is present in every city |
| `network_always_settles` | Under the same assumptions every solution tends to this equilibrium in every city, if at the start infection acts on at least one city |

The library also contains checks of the definitions, which are not part of the comparison: a network with one city is the model for one population, the equilibrium is a constant solution, and the assumptions can be met for all rates and every *R₀ > 1*, also with an arbitrarily long latent period.

The idea of the proof: one measures the distance from the equilibrium by a quantity that contains the present state and a store for the infections that are still to come. Each city loses some of this quantity as long as it is not at rest. What the cities hand to each other cancels if they are weighted in the right way. The steps are written down in German, for [one population](../verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md) and for [networks](../verallgemeinerung/schutzverlauf-sirs-netz-lean/BEWEIS.md).

## What is not covered

- *R₀ ≤ 1*, the speed of settling, and stability as a statement of its own.
- **SEIRS models**, in which recovery begins only after the latent period. Here a latent period is allowed, but the first phase of protection begins with the infection.
- Protection of fixed length or with other distributions, lifelong protection, and gradual loss of protection.
- Deaths from the disease, different death rates within a city, seasons, chance, and people who move between cities.
- Infection rates that are not proportional to the susceptible fraction.

## What others have proved

We do not claim that these results were unknown. Our search was limited, and some papers could not be read in full.

- **The textbook model** for one population, with constant infectiousness in the first phase, has long been known to settle.
- **Chen, Yang and Zhang (2014)** treat one population with births and deaths and infectiousness that depends on the time since infection. They prove global stability for *R₀ > 1* under conditions on the rates. **Enatsu, Nakata and Muroya (2012)** and **Muroya, Enatsu and Nakata (2011)** do the same for distributed delays, under other conditions, and partly for more general laws of infection than here. The survey by **Nakata and others (2014)** notes that these conditions do not cover all parameters.
- **Gripenberg (1981)** has a model for one population with general protection and infectiousness and proves convergence under a condition that links the two.
- **Thieme and van den Driessche (1999)** treat protection with general distributions, for constant infectiousness in a phase that ends at a constant rate.
- **Networks with constant infectiousness.** Gatti and Como (2026) conjectured that such a model always settles. Two earlier entries from this project (PALOMAR-2026-12-24-000328 and PALOMAR-2026-12-25-000226) prove this in Lean.

**Three papers that matter most here are known to us only through abstracts or reviews:**

- **Huo, Yang and Xiang (2019).** The abstract states that "the endemic equilibrium is globally asymptotically stable" if *R₀ > 1*, for an SIRS model with infection age and relapse on a scale-free network. If their model allows a single class of contacts and no relapse, their result **may contain our theorem for one population, wholly or in part**. For networks a special case may be known. We do not know their assumptions. (The passage was passed on to us by Justus Jeserigk; the sessions could not open the page themselves.)
- **Peng and Yang (2020, in Chinese).** The abstract states global stability for *R₀ > 1*, under assumptions on the law of infection, for an SEIRS model with distributed delay and infection at birth.
- **Muroya, Kuniya and Enatsu (2015).** Sufficient conditions for global stability in a model with several groups, fixed delays and relapse.

We cannot say whether these results cover the theorems here or special cases of them.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the proofs on paper and in Lean, the literature search, the reviews, the figure and the texts.
- **Further sessions of Claude Opus 5.6** read the statements before the proofs ([one population](../pruefungen/schutzverlauf-sirs-lean-aussage/BERICHT.md), [networks](../pruefungen/schutzverlauf-sirs-netz-lean-aussage/BERICHT.md)) and the proofs afterwards ([one population](../pruefungen/pr-371.md), [networks](../pruefungen/schutzverlauf-sirs-netz-lean.md)). The proofs that there is exactly one equilibrium came from the sessions that had read the statements, so other sessions reviewed them. All reports are in German. No session has reviewed this entry yet.
- **ChatGPT (Dot)** looked for the three papers that we could not read, and reported their abstracts.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, decided on goals and decides on publication. No idea for a proof came from him.

No model of another family has read the statements or the proofs in Lean of this entry.

## References

- H.-F. Huo, P. Yang, H. Xiang. *Dynamics for an SIRS epidemic model with infection age and relapse on a scale-free network.* [J. Franklin Inst. 356(13) (2019), 7411–7443](https://doi.org/10.1016/j.jfranklin.2019.03.034). Abstract only.
- Peng, Yang. *Threshold dynamical behaviors for an SEIRS epidemic model with distributed delay.* J. Chongqing Normal Univ. (Nat. Sci.) (2020), no. 6, doi 10.11721/cqnuj20200604, in Chinese. Summary in zbMATH only.
- Y. Muroya, T. Kuniya, Y. Enatsu. *Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection.* [Discrete Contin. Dyn. Syst. Ser. B 20(9) (2015), 3057–3091](https://doi.org/10.3934/dcdsb.2015.20.3057). Abstract and review only.
- Y. Chen, J. Yang, F. Zhang. *The global stability of an SIRS model with infection age.* [Math. Biosci. Eng. 11(3) (2014), 449–469](https://doi.org/10.3934/mbe.2014.11.449). Relevant parts read.
- Y. Enatsu, Y. Nakata, Y. Muroya. *Lyapunov functional techniques for the global stability analysis of a delayed SIRS epidemic model.* [Nonlinear Anal. Real World Appl. 13(5) (2012), 2120–2133](https://doi.org/10.1016/j.nonrwa.2012.01.007). Relevant parts read.
- Y. Muroya, Y. Enatsu, Y. Nakata. *Monotone iterative techniques to SIRS epidemic models with nonlinear incidence rates and distributed delays.* [Nonlinear Anal. Real World Appl. 12(4) (2011), 1897–1910](https://doi.org/10.1016/j.nonrwa.2010.12.002). Relevant parts read.
- Y. Nakata, Y. Enatsu, H. Inaba, T. Kuniya, Y. Muroya, Y. Takeuchi. *Stability of epidemic models with waning immunity.* [SUT J. Math. 50(2) (2014), 205–245](https://doi.org/10.55937/sut/1424972727). Relevant parts read.
- G. Gripenberg. *On some epidemic models.* [Quart. Appl. Math. 39(3) (1981), 317–327](https://doi.org/10.1090/qam/636238). Read.
- H. R. Thieme, P. van den Driessche. *Global stability in cyclic epidemic models with disease fatalities.* [Fields Inst. Commun. 21 (1999), 459–472](https://doi.org/10.1090/fic/021/38). Relevant parts of the authors' version read.
- O. Diekmann, R. Montijn. *Prelude to Hopf bifurcation in an epidemic model: analysis of a characteristic equation associated with a nonlinear Volterra integral equation.* [J. Math. Biol. 14(1) (1982), 117–127](https://doi.org/10.1007/BF02154757). Read as a [preprint](https://ir.cwi.nl/pub/7639/7639D.pdf), not compared with the printed version.
- G. Gatti, G. Como. *On the dynamic behavior of the network SIRS epidemic model.* [arXiv:2604.21065](https://arxiv.org/abs/2604.21065) (2026). Read.
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40(1) (1981), 1–9](https://doi.org/10.1137/0140001). Known to us only through other papers.
