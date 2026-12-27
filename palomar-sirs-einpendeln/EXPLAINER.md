# When does an infection with waning immunity settle?

> Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them, or checked that the statements in Lean match this text.
> Authors and reviewers are the same AI model in separate sessions.

![Left: three courses of infectivity with the same R0, one highest on the day of the infection and fading, one between days 3 and 10, one between days 14 and 28. Right: the new infections over eight years. All three start with large waves, which become smaller and end at the same level of 1.78 new infections per 1000 people and day.](figure/three-courses.png)

*One closed population, R₀ = 3, the first phase of protection lasts 10 days on average and the second one year. At the start 1 in 1000 people has just been infected. Only the timing of infectiousness differs. All curves are computed, not proved, and the numbers belong to this example. What Lean proves is said below.*

## The question

Some infections can be caught again and again, because protection ends after a while. Such an infection often comes in waves at first. Do the waves die out until it stays at a fixed level? Or can they go on forever, without seasons or new variants?

One might suspect the timing. If people become infectious only after two weeks, new infections answer late to what happened before, and late answers can cause swings.

## The answer

**In the ordinary SIRS model the timing of infectiousness alone cannot keep waves going forever.** If the infection can spread (*R₀ > 1*), there is exactly one level with infection, and it is approached from every start in which the infected can still infect others. This holds however long the infection and the protection last on average, and whenever people are infectious: early, late, or in several bouts. It also holds in a network of cities with different rates, if the infection can get from every city to every city, perhaps through others. This is proved in Lean.

"Ordinary" refers to protection. After an infection a person passes through two phases and cannot be infected in either of them. Each phase ends at a constant rate, so that its length is random. After the second one the person is fully susceptible again. In the textbook model people are infectious in the first phase and immune in the second. Here they may be infectious at any time, as long as they are still protected themselves.

**With another kind of protection waves can go on forever.** This, too, is proved in Lean, for an example: everybody is infectious for exactly one unit of time, always equally strongly, then immune for a fixed time, and then fully susceptible at one stroke. For suitable values the same wave repeats itself forever. In one example protection, counted from the infection, lasts between 2.2 and 2.4 times as long as the infectious period, and *R₀* lies between 3.2 and 3.6. Others have arbitrarily large swings or arbitrarily long protection.

![Left: the susceptible fraction over 250 days. With protection of exactly the same length it swings between 21 and 41 percent, about every 33 days, without end. With the random time of the ordinary SIRS model it starts at 57 percent and settles at 30 percent within about 100 days. Right: a bar chart of what is proved, by the standard deviation of the time of protection in percent of its mean. Same time for everybody, 0 percent: examples with waves. Any distribution up to 48 percent: waves for a constructed course of infectivity, R0 near 1. Gamma distributions: the same below 71 percent, and always settling from 71 percent on. Ordinary SIRS model, from 71 to below 100 percent: always settles.](figure/fixed-protection.png)

*a: computed, not proved. Protection lasts 2.314 times as long as the infectious period and R₀ = 3.371, that is, about 10 days infectious and then 13 days immune. b: what the theorems say. "Constructed course" means a course of infectivity that is constructed to fit the distribution and R₀. The range of the ordinary SIRS model, for a closed population, is a calculation by hand.*

**Only the kind of protection makes the difference in this example.** Take such a wave and replace the fixed time of protection by the random one of the ordinary SIRS model. Keep *R₀*, the mean time of protection, the mean infectivity at every time since the infection, and the number of infections at every time in the past. Then the infection settles. Who infects how much necessarily changes: for some people protection now ends earlier, and the others are more infectious on average. The susceptible fraction at the start differs as well (57% instead of 41% in the figure), since the same past infections protect for different times.

**Much depends on how much the time of protection varies from person to person,** measured as standard deviation divided by mean. If protection lasts 12 months on average, 71% means a standard deviation of about 8.5 months, and 48% one of about 5.8 months. For gamma distributions, a common family, there is an exact limit at about 71% (shape 2), in one closed population:

- **From 71% on, every infection with *R₀ > 1* settles,** whenever people are infectious.
- **Below 71% there are waves that never end, for some course of infectivity.** This course is constructed to fit and is artificial, and the theorem covers only *R₀* close to 1. According to a calculation, the proof reaches *R₀* of about 1.31 at a variation of 58%, and only about 1.03 at 67%. In our simulations the infection also settles below 71% with some other courses of infectivity.

The ordinary SIRS model with two phases of equal mean length is a gamma distribution of shape 2 and lies exactly at this limit.

The limit does not carry over to other distributions with the same variation. For example, if nine in ten people are protected for one unit of time and the tenth for nine, the variation is 133%, and there are such waves for some course of infectivity (from a theorem in the library and a short calculation by hand). What holds for all of them is weaker: if the time of protection varies by at most 48.34%, there are such waves, again for some course of infectivity and *R₀* close to 1. A variation above 48% does not mean that the infection settles.

**Caution at high case numbers does not change the answer for ordinary protection.** People may avoid contacts as the risk of infection around them grows, or contacts with several infectious people may count only once. Then the rate of infection grows more slowly than the number of infectious people. Even so every infection with *R₀ > 1* settles, in one population and in networks as above, also with births and deaths. Two conditions belong to this: the caution follows the present risk of infection, that is, the force of infection, without delay, and it is never so strong that more infectious people infect fewer. This, too, is proved in Lean.

**A known model with a fixed delay also settles, for every positive rate of losing protection.** In system (6.1) of Enatsu, Nakata and Muroya (Acta Math. Sci. 2012) new infections depend on the number of infectious people a fixed time earlier, with saturation: many infectious people have less than a proportional effect. For *R₀ > 1* global stability was known if protection is lost quickly enough or slowly enough. The authors called the case in which neither of their two conditions holds an open problem. For this system we prove in Lean that the equilibrium with infection is globally asymptotically stable for all *R₀ > 1*, every positive rate of losing protection, every delay and every start with infection, whatever the size of the population at the start. This includes the case left open. It means that courses that start near the equilibrium stay near it, and that every course with infection at the start tends to it. This theorem does not cover the paper's general model with distributed delays and other laws of infection. We do not know whether others have shown this before.

An example of the case left open: with *B = 10*, *μ = 0.02*, *β = 0.05*, *γ = 0.077* and *α = 0.1*, in the notation of the paper, the two conditions cover rates of losing protection above about 0.0445 and below a bound of at most about 0.0044. The rate *δ = 0.03* lies in between. These numbers only show that the case occurs; *R₀* would be about 258, so they do not describe a real disease.

<!-- OFFEN: Der Lean-Beweis zur festen Verzögerung (delay_*) ist noch nicht geprüft. Danach den Prüfbericht unter "Who did what" verlinken und diese Zeile entfernen. -->
<!-- OFFEN: Der volle Lauf auf GitHub samt Comparator steht für diesen Eintrag noch aus. Vor dem Einreichen diese Zeile entfernen. -->

## What it means, and what it does not

- **Within the model:** with ordinary protection, waves that never die out cannot be explained by the timing of infectiousness, nor by caution of the kind described above. Something else must be at work, such as seasons, new variants, people who react late or overreact, or a time of protection that varies little between people. The theorems do not say that any of these causes waves in a given case.
- **The mean time of protection is not enough** to tell whether an infection settles.
- **The examples with waves are artificial.** The theorems do not say for which values there are waves, whether a wave survives a disturbance, or that other starts lead to one. In our simulations the wave in the figure attracts nearby courses, while two waves with longer protection are unstable. At other values the infection can settle: with protection 2.2 times as long as the infectious period and *R₀ = 3* it did so in a simulation.
- **For real diseases nothing follows.** The time that people are protected is not known to follow this simple rule, and real protection usually fades gradually instead of ending at one moment.
- **"Settles" says nothing about time.** In the figure at the top it takes several years, and the waves on the way are far higher than the final level. The theorems do not say how long it takes.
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

**Caution.** In every city *Fᵢ* is replaced by *gᵢ(Fᵢ)* wherever new infections are counted. Here *gᵢ(0) = 0*, *gᵢ* does not decrease, *gᵢ(x)/x* does not increase, and at 0 it has a finite positive slope *rᵢ*. Examples are *min(x, b)*, *x/(1 + bx)* and *(1 − e^(−bx))/b*. *R₀* is taken while there are few infections: the entries of the matrix are multiplied by *rᵢ*.

| Theorem | What it says |
|---|---|
| `caution_exactly_one_course` | Every start has exactly one solution, and nothing in it is negative |
| `caution_exactly_one_level` | For an irreducible network with *R₀ > 1* there is exactly one equilibrium with infection, and the infection is present in every city |
| `caution_always_settles` | Under the same assumptions every solution tends to it in every city, if at the start infection acts on at least one city |
| `caution_one_population` | One population: the force of infection at the equilibrium is the only positive solution of an explicit equation, and every solution with infection at the start tends to it |
| `caution_examples` | The three examples above and *g(x) = x* satisfy the conditions |

**A fixed delay and saturation.** System (6.1) of Enatsu, Nakata and Muroya (2012), in numbers of people:

    S'(t) = B − μ S(t) − β S(t) G(I(t−h)) + δ R(t)
    I'(t) = β S(t) G(I(t−h)) − (μ + γ) I(t)
    R'(t) = γ I(t) − (μ + δ) R(t),        G(x) = x/(1 + αx)

All data are positive; only *δ = 0* is also allowed, but the theorems on solutions and stability need *δ > 0*. Here *R₀ = Bβ/(μ(μ + γ))*. At the start *S(0)*, *R(0)* and *I* on *[−h, 0]* are given, not negative, and *I* is continuous.

| Theorem | What it says |
|---|---|
| `delay_exactly_one_course` | Every start has exactly one solution, nothing in it is negative, and the size of the population tends to *B/μ* |
| `delay_exactly_one_level` | For *R₀ > 1* there is exactly one equilibrium with infection, with explicit values |
| `delay_globally_stable` | For *R₀ > 1* and *δ > 0* this equilibrium is globally asymptotically stable |
| `delay_both_conditions_fail` | In particular if the conditions (6.2) and (6.3) of the paper both fail. This is contained in the line above and shows the relation to the paper |
| `delay_both_fail_example` | This case occurs, whatever constants are used in (6.3) |

**Protection of other kinds.** The same equations for one closed population, with a general protection: *Q(a)* is the probability of being still protected at time *a* after the infection, *J(t) = S(t)F(t)* the number of new infections, given for *t < 0*:

    S(t) = 1 − ∫₀^∞ Q(a) J(t−a) da
    F(t) = ∫₀^∞ λ(a) J(t−a) da

| Theorem | What it says |
|---|---|
| `waves_exist` | Protection of fixed length: for every *n ≥ 1* and every *q* there is a wave that never ends, with protection more than *2n − 1* times as long as the infectious period and swings of at least the factor *q* |
| `wave_in_numbers` | One of them has protection between 2.2 and 2.4 times as long as the infectious period, *R₀* between 3.2 and 3.6, and swings of at least the factor 1.5 |
| `settles_with_ordinary_protection` | Any such wave with the fixed time replaced by the protection of the ordinary SIRS model with the same mean: every solution tends to the equilibrium |
| `past_determines_course` | The past determines the solution, so the wave is the only solution with its past |
| `ordinary_case` | Without births and deaths, the model with two phases satisfies the equations above if its start comes from a past. So both parts are about the same model |
| `little_variation_gives_waves` | Any distribution of the time of protection with finite variance and a variation of at most 0.4834: there is an *R₁ > 1* such that for every *R₀* between 1 and *R₁* some admissible infectivity has a wave that never ends |
| `gamma_waves` | The same for every gamma distribution of shape *k > 2*, whose variation is *1/√k* |
| `gamma_exactly_one_course` | Gamma distributed time of protection, any shape: every admissible past has exactly one solution, and nothing in it is negative |
| `gamma_settles` | Shape *k ≤ 2*: for every admissible infectivity with *R₀ > 1*, every solution whose past contains infection tends to the equilibrium |
| `gamma_exact_limit` | For every shape, *k ≤ 2* is equivalent to each of these: the variation is at least *1/√2*; every such solution settles, for every admissible infectivity with *R₀ > 1*; there is no wave that never ends, for any of them |

The library also contains checks of the definitions, which are not part of the comparison: a network with one city is the model for one population, without caution the model with caution is the one above, the equilibrium is a constant solution, and the assumptions can be met for all rates and every *R₀ > 1*, also with an arbitrarily long latent period.

The idea of the proof: one measures the distance from the equilibrium by a quantity that contains the present state and a store for the infections that are still to come. Each city loses some of this quantity as long as it is not at rest. What the cities hand to each other cancels if they are weighted in the right way. The steps are written down in German, for [one population](../verallgemeinerung/schutzverlauf-sirs-lean/BEWEIS.md) and for [networks](../verallgemeinerung/schutzverlauf-sirs-netz-lean/BEWEIS.md). The waves for [protection of fixed length](../verallgemeinerung/feste-schutzdauer-lean/BEWEIS.md) come from an explicit formula with elliptic functions, those for [little variation](../verallgemeinerung/schutzschwankung-lean/BEWEIS.md) from the implicit function theorem. For [gamma distributions](../verallgemeinerung/schutzverlauf-gamma-lean/BEWEIS.md) of shape at most 2 the distance from the equilibrium is measured in a similar way as above, with a memory of all past infections. For [caution](../verallgemeinerung/schutzverlauf-vorsicht-lean/BEWEIS.md) one more inequality is needed, which compares the response with a proportional one. The proof for the [fixed delay](../verallgemeinerung/schutzverlauf-verzoegerung-lean/BEWEIS.md) follows that one, with an error from the size of the population that dies out quickly enough.

## What is not covered

- *R₀ ≤ 1*, the speed of settling, and, except for the model with a fixed delay, stability as a statement of its own.
- For the model with a fixed delay: distributed delays, other laws of infection than the one above, and *δ = 0*.
- **SEIRS models**, in which recovery begins only after the latent period. Here a latent period is allowed, but the first phase of protection begins with the infection.
- For protection of fixed length: stability of the waves, their smallest period, other starts, for which values there are waves, births and deaths, networks.
- Which distributions other than the two families here make every infection settle, gamma distributed protection with births and deaths or in networks, lifelong protection, and gradual loss of protection.
- Deaths from the disease, different death rates within a city, seasons, chance, and people who move between cities.
- Caution that follows reported cases, the number of new infections or the number of deaths instead of the present force of infection, comes with a delay, or is so strong that more infectious people infect fewer. Caution together with another kind of protection than that of the ordinary SIRS model.
- Infection rates that are not proportional to the susceptible fraction.

## What others have proved

We do not claim that these results were unknown. Our search was limited, and some papers could not be read in full.

- **The textbook model** for one population, with constant infectiousness in the first phase, has long been known to settle.
- **Chen, Yang and Zhang (2014)** treat one population with births and deaths and infectiousness that depends on the time since infection. They prove global stability for *R₀ > 1* under conditions on the rates. **Enatsu, Nakata and Muroya (2012)** and **Muroya, Enatsu and Nakata (2011)** do the same for distributed delays, under other conditions, and partly for more general laws of infection than here. The survey by **Nakata and others (2014)** notes that these conditions do not cover all parameters.
- **Gripenberg (1981)** has a model for one population with general protection and infectiousness and proves convergence under a condition that links the two.
- **Thieme and van den Driessche (1999)** treat models with constant infectiousness in a phase that ends at a constant rate and protection of arbitrarily distributed length. We know the authors' version, not the printed one.
- **Networks with constant infectiousness.** Gatti and Como (2026) conjectured that such a model always settles. Two earlier entries from this project (PALOMAR-2026-12-24-000328 and PALOMAR-2026-12-25-000226) prove this in Lean.
- **Waves with protection of fixed length.** Sustained oscillations in this class of models have been known since the early 1980s (Hethcote, Stech and van den Driessche 1981; Diekmann and Montijn 1982). The case of fixed infectious and fixed immune periods was studied numerically by Gonçalves, Abramson and Gomes (2011). Gripenberg (1980) is about periodic solutions of an epidemic model; we have not read this paper and do not know whether it covers a fixed time of protection.
- **The formula for the wave** is known in another field. It solves the equation for travelling waves of the Volterra lattice (Kac and van Moerbeke 1975), whose elliptic solutions are known (Veselov 1987, as cited by Petrera, Pfadler and Suris; Berntson 2017). A related equation has an explicit elliptic solution by Nakata (2020).
- **Variation of the time of protection.** Gonçalves, Abramson and Gomes (2011) calculate for gamma distributions and constant infectiousness when small disturbances grow. For the immune period after the infectious one they find waves possible for every shape above 1; our limit, shape 2, is about the whole time from the infection. Scarabel, Coldwell and Cassidy (2026) study this class of models numerically, also with gamma distributed durations. They find that the shape of the distribution strongly influences stability, even with the same *R₀* and the same mean durations, and that a stable equilibrium can exist next to a stable wave. The proof uses the condition that the mean of *sin(ωζ)*, *ζ* the time of protection, is never negative. It is known in probability theory, also that gamma distributions of shape at most 2 satisfy it (Lin and Hu). Anderson (1993) judges the stability of delay systems by the relative variance of the delay, and Ehm, Gneiting and Richards (2004) solve a related extremal problem; we have not read these two papers and cannot say whether they contain our bound of 48.34%.
- **Saturation.** Enatsu, Nakata and Muroya (2012) allow practically the same class of saturating functions, for one population with births and deaths, and prove global stability under a condition on the rates. There the function acts on the infectious people inside the delay integral, here on the whole force of infection, so neither result contains the other as it stands. With one fixed delay the two places coincide. Bentout and Touaoula treat saturation of the whole force of infection with infection age, but with lasting protection.
- **The model with a fixed delay.** In a second paper of 2012 (Acta Math. Sci.) the same authors treat slow loss of protection under a further condition. At the end of section 6 they call the global stability in system (6.1) an open problem if this condition and the one for fast loss, which they attribute to Muroya, Enatsu and Nakata (2011), both fail. Two further papers name related open questions in more general models (Enatsu, Messina and others 2012; Enatsu and Nakata 2014); our theorem does not answer those. Enatsu and Nakata (2014) prove local stability for all rates, that is, small disturbances die out, as long as more infectious people never infect fewer. We found no later paper that settles the case left open for system (6.1), but our search was limited: we looked through the titles of the citing papers listed by Semantic Scholar, and have not read some papers that may be relevant in full (Tang, Teng and Abdurahman 2016; Kaddar, Elkhaiar and Eladnani 2016; Bai and Mu 2018; Peng and Yang 2020).
- **In Lean.** In a limited search of public Lean repositories and of the Palomar registry on 27 December 2026 we found no Lean proof of these theorems by others. The closest work we found is in [atlas-lean](https://github.com/facebookresearch/atlas-lean/tree/59c1512): a proof that, in a model with random infectivity, waning immunity and recurrent vaccination (Foutel-Rodier, Charpentier and Guérin 2025) and for protection of SIRS type, an equilibrium with infection exists exactly above a threshold and is then unique, without a statement on convergence; and proofs of convergence for models with constant rates. We have read these statements or their documentation but not checked the proofs. The search has gaps, listed in [the report](../literatur/2026-12-27_sirs-lean-repos.md) (in German).

**Three papers that matter most here are known to us only through abstracts or reviews:**

- **Huo, Yang and Xiang (2019).** The abstract states that "the endemic equilibrium is globally asymptotically stable" if *R₀ > 1*, for an SIRS model with infection age and relapse on a scale-free network. If their model allows a single class of contacts and no relapse, their result **may contain our theorem for one population, wholly or in part**. For networks a special case may be known. We do not know their assumptions. (The passage was passed on to us by Justus Jeserigk; the sessions could not open the page themselves.)
- **Peng and Yang (2020, in Chinese).** The summary in zbMATH states global stability for *R₀ > 1*, under assumptions on the law of infection, for an SEIRS model with distributed delay and infection at birth.
- **Muroya, Kuniya and Enatsu (2015).** Sufficient conditions for global stability in a model with several groups, fixed delays and relapse.

We cannot say whether these results cover the theorems here or special cases of them.

## Who did what

The main work was done by an AI model.

- **Claude Opus 5.6** (Anthropic), in several sessions of Claude Code: the proofs on paper and in Lean, the literature search, the reviews, the figures and the texts.
- **Further sessions of Claude Opus 5.6** read the statements before the proofs ([one population](../pruefungen/schutzverlauf-sirs-lean-aussage/BERICHT.md), [networks](../pruefungen/schutzverlauf-sirs-netz-lean-aussage/BERICHT.md), [fixed length](../pruefungen/feste-schutzdauer-lean-aussage/BERICHT.md), [little variation and gamma distributions](../pruefungen/schutzschwankung-gamma-lean-aussagen/BERICHT.md), [caution](../pruefungen/schutzverlauf-vorsicht-lean-aussage/BERICHT.md), fixed delay [with a restriction](../pruefungen/schutzverlauf-verzoegerung-lean-aussage/BERICHT.md) and [as it stands here](../pruefungen/schutzverlauf-verzoegerung-lean-aussage-2/BERICHT.md)) and the proofs afterwards ([one population](../pruefungen/pr-371.md), [networks](../pruefungen/schutzverlauf-sirs-netz-lean.md), [fixed length](../pruefungen/pr-393.md), [little variation](../pruefungen/pr-395.md), [caution](../pruefungen/schutzverlauf-vorsicht-lean/BERICHT.md), [gamma distributions](../pruefungen/schutzverlauf-gamma-lean-beweis/BERICHT.md)). For caution and for gamma distributions, the session that read the statement supplied parts of the proof, and another session reviewed all of it. The proofs that there is exactly one equilibrium came from the sessions that had read the statements, so other sessions reviewed them. All reports are in German. The statement on the exact limit for gamma distributions and one line in the definition of a wave of fixed length were read only together with the proofs. Another session then read [this whole entry](../pruefungen/eintrag-sirs-einpendeln.md); its remarks on the texts were taken up.
- A model run by **Antigravity** (Google; Gemini 4 Helium, high, according to Justus Jeserigk) read [an earlier written proof](../pruefungen/gegenlesen-antigravity-sirs-satz.md) of convergence, which differs from the one in Lean. It found gaps, which were closed.
- **ChatGPT (Dot)** looked for the three papers that we could not read, and reported their abstracts.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, decided on goals and decides on publication. No idea for a proof came from him.

No model of another family has read the statements or the proofs in Lean of this entry.

## References

- H.-F. Huo, P. Yang, H. Xiang. *Dynamics for an SIRS epidemic model with infection age and relapse on a scale-free network.* [J. Franklin Inst. 356(13) (2019), 7411–7443](https://doi.org/10.1016/j.jfranklin.2019.03.034). Abstract only.
- Peng, Yang. *Threshold dynamical behaviors for an SEIRS epidemic model with distributed delay.* J. Chongqing Normal Univ. (Nat. Sci.) (2020), no. 6, doi 10.11721/cqnuj20200604, in Chinese. Summary in zbMATH only.
- Y. Muroya, T. Kuniya, Y. Enatsu. *Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection.* [Discrete Contin. Dyn. Syst. Ser. B 20(9) (2015), 3057–3091](https://doi.org/10.3934/dcdsb.2015.20.3057). Abstract and review only.
- Y. Chen, J. Yang, F. Zhang. *The global stability of an SIRS model with infection age.* [Math. Biosci. Eng. 11(3) (2014), 449–469](https://doi.org/10.3934/mbe.2014.11.449). Relevant parts read.
- Y. Enatsu, Y. Nakata, Y. Muroya. *Lyapunov functional techniques for the global stability analysis of a delayed SIRS epidemic model.* [Nonlinear Anal. Real World Appl. 13(5) (2012), 2120–2133](https://doi.org/10.1016/j.nonrwa.2012.01.007). Relevant parts read.
- Y. Enatsu, Y. Nakata, Y. Muroya. *Global stability of SIRS epidemic models with a class of nonlinear incidence rates and distributed delays.* [Acta Math. Sci. 32(3) (2012), 851–865](https://doi.org/10.1016/S0252-9602%2812%2960066-6). Read in the authors' version.
- Y. Enatsu, Y. Nakata. *Stability and bifurcation analysis of epidemic models with saturated incidence rates: An application to a nonmonotone incidence rate.* [Math. Biosci. Eng. 11(4) (2014), 785–805](https://doi.org/10.3934/mbe.2014.11.785). Read.
- Y. Enatsu, E. Messina, Y. Nakata, Y. Muroya, E. Russo, A. Vecchio. *Global dynamics of a delayed SIRS epidemic model with a wide class of nonlinear incidence rates.* [J. Appl. Math. Comput. 39 (2012), 15–34](https://doi.org/10.1007/s12190-011-0507-y). Relevant parts of the authors' version read.
- Q. Tang, Z. Teng, X. Abdurahman. *A new Lyapunov function for SIRS epidemic models.* [Bull. Malays. Math. Sci. Soc. 40(1) (2017), 237–258](https://doi.org/10.1007/s40840-016-0315-5), online 2016. Not read.
- A. Kaddar, S. Elkhaiar, F. Eladnani. *Global asymptotic stability of a generalized SEIRS epidemic model.* [Differ. Equ. Dyn. Syst. 28(1) (2020), 217–227](https://doi.org/10.1007/s12591-016-0313-y), online 2016. Not read.
- Y. Bai, X. Mu. *Global asymptotic stability of a generalized SIRS epidemic model with transfer from infectious to susceptible.* [J. Appl. Anal. Comput. 8(2) (2018), 402–412](https://doi.org/10.11948/2018.402). Abstract only.
- Y. Muroya, Y. Enatsu, Y. Nakata. *Monotone iterative techniques to SIRS epidemic models with nonlinear incidence rates and distributed delays.* [Nonlinear Anal. Real World Appl. 12(4) (2011), 1897–1910](https://doi.org/10.1016/j.nonrwa.2010.12.002). Relevant parts read.
- Y. Nakata, Y. Enatsu, H. Inaba, T. Kuniya, Y. Muroya, Y. Takeuchi. *Stability of epidemic models with waning immunity.* [SUT J. Math. 50(2) (2014), 205–245](https://doi.org/10.55937/sut/1424972727). Relevant parts read.
- G. Gripenberg. *On some epidemic models.* [Quart. Appl. Math. 39(3) (1981), 317–327](https://doi.org/10.1090/qam/636238). Read.
- H. R. Thieme, P. van den Driessche. *Global stability in cyclic epidemic models with disease fatalities.* [Fields Inst. Commun. 21 (1999), 459–472](https://doi.org/10.1090/fic/021/38). Relevant parts of the authors' version read.
- O. Diekmann, R. Montijn. *Prelude to Hopf bifurcation in an epidemic model: analysis of a characteristic equation associated with a nonlinear Volterra integral equation.* [J. Math. Biol. 14(1) (1982), 117–127](https://doi.org/10.1007/BF02154757). Read as a [preprint](https://ir.cwi.nl/pub/7639/7639D.pdf), not compared with the printed version.
- G. Gatti, G. Como. *On the dynamic behavior of the network SIRS epidemic model.* [arXiv:2604.21065](https://arxiv.org/abs/2604.21065) (2026). Read.
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40(1) (1981), 1–9](https://doi.org/10.1137/0140001). Known to us only through other papers.
- S. Gonçalves, G. Abramson, M. F. C. Gomes. *Oscillations in SIRS model with distributed delays.* [Eur. Phys. J. B 81(3) (2011), 363–371](https://doi.org/10.1140/epjb/e2011-20054-9), [arXiv:0912.1250](https://arxiv.org/abs/0912.1250). Relevant parts read.
- F. Scarabel, H. Coldwell, T. Cassidy. *Genuine and spurious bistability in a simple epidemic model with waning immunity.* [Math. Biosci. 396 (2026), 109671](https://doi.org/10.1016/j.mbs.2026.109671). Relevant parts of the [arXiv version](https://arxiv.org/abs/2511.09196) read.
- F. Foutel-Rodier, A. Charpentier, H. Guérin. *Optimal vaccination policy to prevent endemicity: a stochastic model.* [J. Math. Biol. 90 (2025), 10](https://doi.org/10.1007/s00285-024-02171-z), [arXiv:2306.13633](https://arxiv.org/abs/2306.13633). Not read for this entry, only the statements in atlas-lean.
- G. Gripenberg. *Periodic solutions of an epidemic model.* [J. Math. Biol. 10(3) (1980), 271–280](https://doi.org/10.1007/BF00276986). Not read.
- Y. Nakata. *An explicit periodic solution of a delay differential equation.* [J. Dyn. Diff. Equ. 32(1) (2020), 163–179](https://doi.org/10.1007/s10884-018-9681-z). Read in the [arXiv version](https://arxiv.org/abs/1801.09244).
- M. Kac, P. van Moerbeke. *On an explicitly soluble system of nonlinear differential equations related to certain Toda lattices.* [Adv. Math. 16(2) (1975), 160–169](https://doi.org/10.1016/0001-8708(75)90148-6). Not read.
- A. P. Veselov. *Integration of the stationary problem for a classical spin chain.* [Theor. Math. Phys. 71(1) (1987), 446–450](https://doi.org/10.1007/BF01029106). Not read, cited after Petrera, Pfadler and Suris.
- M. Petrera, A. Pfadler, Yu. B. Suris. *On the construction of elliptic solutions of integrable birational maps.* [arXiv:1409.1741](https://arxiv.org/abs/1409.1741). Relevant part read.
- B. Berntson. *Integrable delay-differential equations.* [PhD thesis, University College London (2017)](https://discovery.ucl.ac.uk/id/eprint/1566618/1/Main.pdf). Relevant part read.
- G. D. Lin, C.-Y. Hu. *Absolute moments in terms of characteristic functions.* [arXiv:1809.07460](https://arxiv.org/abs/1809.07460). Relevant parts read.
- R. F. V. Anderson. *The relative variance criterion for stability of delay systems.* [J. Dyn. Diff. Equ. 5(1) (1993), 105–128](https://doi.org/10.1007/BF01063737). Not read.
- W. Ehm, T. Gneiting, D. Richards. *Convolution roots of radial positive definite functions with compact support.* [Trans. Amer. Math. Soc. 356(11) (2004), 4655–4685](https://doi.org/10.1090/S0002-9947-04-03502-0). Not read.
- S. Bentout, T. M. Touaoula. *Global analysis of an infection age SEI model with a large class of nonlinear incidence rates.* [arXiv:1708.05726](https://arxiv.org/abs/1708.05726). Relevant parts read.
