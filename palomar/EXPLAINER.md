# When does an epidemic with fading immunity settle?

> **Draft, 22 December 2026.** The text was written by an AI model (Claude Opus 5.6). No mathematician has
> read it. The proofs for the basic model are in Lean and reviewed by separate sessions of the same AI model.
> The proofs with births and with a latent period are in Lean too, but their review is not finished.

## The question

Some infections leave immunity that fades. People go round in a circle: susceptible, infected, immune,
susceptible again. Now take several cities that infect each other, each with its own recovery rate and its
own speed of losing immunity, and with any infection rates between them. Does the number of infected people settle at a fixed level, or can it swing
up and down forever?

A standard model of this circle is the *network SIRS model*. In city *i*, let *xᵢ*, *yᵢ*, *zᵢ* be the
fractions of susceptible, infected and immune people, so *xᵢ + yᵢ + zᵢ = 1*:

```
xᵢ' = δᵢ zᵢ − xᵢ Σⱼ Wᵢⱼ yⱼ        susceptible
yᵢ' = xᵢ Σⱼ Wᵢⱼ yⱼ − γᵢ yᵢ        infected
zᵢ' = γᵢ yᵢ − δᵢ zᵢ               immune
```

*γᵢ* is the recovery rate, *δᵢ* the rate at which immunity is lost, and *Wᵢⱼ* says how strongly city *j*
infects city *i*. One number summarises the rates, the basic reproduction number *R₀*. It is the spectral
radius (largest eigenvalue) of the matrix with entries *Wᵢⱼ/γᵢ*.

## The theorem

Assume that all rates *γᵢ*, *δᵢ* are positive and that the infection can travel from every city to every
other one, in both directions, possibly through other cities. No other condition is put on the rates. There may be
any number of cities, city A may infect city B more strongly than the other way round, and direct connections may
be one-way.

- **If *R₀ ≤ 1*, the disease dies out**, whatever the start.
- **If *R₀ > 1*, the disease stays, at one fixed level.** There is exactly one state in which the disease
  persists (the *endemic equilibrium*). Every start with at least one infected city converges to it.
- In both cases the final state is *stable*: a small disturbance stays small.

**The same holds for two richer models**, again without a condition on the rates:

- **with births and deaths.** People in city *i* are born and die at the same rate *μᵢ ≥ 0*. Everybody is born
  susceptible, and the disease does not kill. For *μ = 0* this is the basic model, so this theorem contains
  the first one.
- **with a latent period**, with or without births. Infected people first spend some time in a fourth state
  *aᵢ* in which they do not yet infect others, and leave it at rate *αᵢ > 0*. This is a separate theorem: the
  basic model is only its limit for ever shorter latent periods. For *R₀ > 1*, one city with latent people is enough
  for convergence to the endemic equilibrium, even if nobody is infectious yet.

In these models *R₀* takes the additional rates into account. The basic model remains the main point, because
the open question in the literature was asked for it.

**What the models assume.**

- New infections are proportional to the susceptible fraction times the infectious fraction (mass action). There
  is no saturation, and people do not change their behaviour.
- Nobody moves from one city to another. The cities only infect each other.
- The disease does not kill.
- Each city keeps its size, because its birth rate equals its death rate. The models work with fractions that sum
  to 1 in each city. A population whose size changes over time is not covered.
- There is no chance. Real outbreaks with few cases can end by themselves; the models do not show this.

![Left: five very different starts in a network of three cities end at the same level. Middle: the function V falls along each of them. Right: with immunity lost in twenty stages instead of one, the infection returns in waves.](figure/figure.svg)

*Figure. Basic model. Left: three cities in a one-way ring; infected fraction in city 1 for five starts. Middle: the
function V of the next section along the same five solutions. Right: a different model, not covered by the
theorem. One city, R₀ = 3, immunity lasts 20 times as long as the infection on average, but is lost in one
stage or in twenty. Time is measured in average infectious periods (left and middle: of city 1).
Numerical illustration, not part of the proof; made by [`figure/figure.py`](figure/figure.py).*

## Why it is true for *R₀ > 1*

The proof uses one function *V* of the state that behaves like height in a valley. It is zero at the
equilibrium and positive everywhere else. Take any solution that starts with an infection. Right after the start the
infection is present in every city, and from then on *V* strictly decreases as long as the equilibrium is not
reached. A solution can then only end at the bottom.

**The function.** For a quantity *q* with equilibrium value *q\** let

```
G(q) = q − q* − q* ln(q/q*)
```

*G* is zero at *q = q\** and positive elsewhere, and it grows without bound when *q* approaches zero. In the
basic model the function is

```
V = Σᵢ cᵢ [ G(xᵢ) + G(yᵢ) + yᵢ* G(zᵢ) ]
```

Each state (susceptible, infected, immune) enters through the same expression. Only the weights need care.

**Why it falls.**

1. **Weights between cities.** The numbers *cᵢ > 0* are chosen so that the matrix *βᵢⱼ = cᵢ xᵢ\* Wᵢⱼ yⱼ\** has
   equal row and column sums. Then what one city gains from its neighbours and what they gain from it cancel in
   the total.
2. **Weight of the immune term.** With the weight *yᵢ\** the remaining terms of each city combine into a sum
   with one sign. Here one uses that *x + y + z = 1*.
3. **The result.** Let *h(r) = r − 1 − ln r*, which is never negative and is zero only for *r = 1*. With
   *s = x/x\**, *v = y/y\**, *u = z/z\** one gets

   ```
   V' = − Σᵢⱼ βᵢⱼ h(sᵢ vⱼ/vᵢ)
        − Σᵢ cᵢ δᵢ zᵢ* [ (1 − xᵢ) ( h(uᵢ/sᵢ) + h(1/uᵢ) ) + xᵢ h(1/sᵢ) ]
   ```

   Every term pushes *V* down. The sum is zero only at the equilibrium.
4. **No escape at the edge.** *V* grows without bound when any fraction approaches zero. As it never increases,
   the solution stays away from the edge, and *V* keeps falling until the equilibrium is reached.

The same function gives stability: close to the equilibrium *V* is small, and since it never grows, the
solution cannot leave.

**With births** the immune term gets the weight *δᵢ yᵢ\*/(δᵢ + μᵢ)* instead of *yᵢ\**, and *V'* gets further
terms, all of the same sign.

**With a latent period** a term *G(aᵢ)* is added and the weights change. Without births the bracket is
*G(x) + G(a) + (1 + a\*) G(y) + (a\* + y\*) G(z)*. Now one term of *V'* can have the wrong sign. An additional
inequality shows that the other terms always outweigh it. This is the hardest step of the proof.

**What is different here.** In the related papers that we could read, the immune fraction enters such a function as
a square, *(z − z\*)²*, and the theorems for several cities need extra conditions.

## Why it is true for *R₀ ≤ 1*

In the basic model there is a positive number *vᵢ* for each city with *Σⱼ Wᵢⱼ vⱼ ≤ γᵢ vᵢ*. Look at the city
where *yᵢ/vᵢ* is largest. New infections there cannot make up for recoveries, because some people are infected or
immune and cannot be infected again. So this largest value falls, and it cannot stop above zero. Once the
infection is gone, immunity fades as well. In the two richer models the same idea works; the largest value is then
taken over all states except the susceptible one, each with a suitable factor.

## What is proved, and what was known

"In Lean, reviewed" means: accepted by Lean, and a separate session of the same AI model compared the statement
with its plain-language form and checked the proof. "In Lean, review pending" means that the second part is not
finished.

**Basic model**

| Statement | Known before | Here |
|---|---|---|
| Solutions exist, are unique and stay meaningful | yes, Gatti and Como, Lemma 1 | in Lean, reviewed |
| *R₀ ≤ 1*: the disease dies out, stably | yes, Gatti and Como, Theorem 2 | in Lean, reviewed |
| *R₀ > 1*: the endemic equilibrium exists and is unique | yes, Gatti and Como, Corollary 1 | in Lean, reviewed |
| *R₀ > 1*: it is stable | yes, Gatti and Como, Theorem 3 | in Lean, reviewed |
| *R₀ > 1*: every start with an infection converges to it | for one city; if *W* has rank one and all recovery rates are equal (Gatti and Como, Proposition 2); under other extra conditions. In general conjectured by Gatti and Como (2026) | in Lean, reviewed |
| The function *V* above falls along every solution | the terms in *x* and *y* and the weights *cᵢ*: known technique | in Lean, review pending |

**Richer models**

| Statement | Known before | Here |
|---|---|---|
| With births and deaths: the whole theorem and *V* | under extra conditions (Lin and So; Muroya, Enatsu and Kuniya; Muroya and Kuniya) | in Lean, review pending |
| With a latent period: the whole theorem and *V* | for one city; for several cities **unclear**, see below | in Lean, review pending |

One result exists only on paper and is not part of this entry: if people already infect others in the first
stage, the same method works under an additional condition.

**Is any of this new? Unknown.** The question itself is old: Lin and So called it an outstanding open problem in
1993, for a model with births that contains the basic one. A search on 22 December 2026 found no earlier proof.
But it did not cover MathSciNet, zbMATH or Google Scholar, and we could not read these papers:

- **Fan, Hao, Sun and Wei (2018)** treat several populations with a latent period and vaccination. This is the most
  important gap: without vaccination their model may be the one considered here. We do not know whether they need
  conditions on the rates. The paper may contain all or part of the theorem with a latent period.
- **Muroya, Kuniya and Enatsu (2015)** treat several populations with delays and relapse. The abstract announces
  sufficient conditions for small and for large rates of immunity loss. The paper may contain part of the results.
- **Tang, Teng and Abdurahman (2017)** give a new Lyapunov function for one population. It may already contain the term
  *G(z)*.

**What the method takes from others.** Terms of the form *G* go back to Volterra and were used systematically by
Goh. The choice of the weights *cᵢ* for models with several populations is due to Guo, Li and Shuai. For one city, global
stability was known for the basic model, and for the model with a latent period it is due to Lu and Lu (2017,
according to the abstract).

## What it means for real epidemics

Within these models, neither differences between cities nor their connections can keep an epidemic swinging.
After an outbreak there may be further waves, but in the end they die down and a fixed level remains. If a real
infection keeps returning in waves of equal size, the reason must be something that these models leave out,
such as seasons, changing behaviour, new variants, chance, or a more regular course of immunity. Constant
births or a latent period of the kind considered here are not enough either.

The theorem does **not** say how long the settling takes, how large the first wave is, or what happens for a
particular disease. It gives no advice on any measure.

## Where the theorem stops

- **Immunity that ends after a more regular time.** In the models, a person's immunity can end at any moment
  with the same probability, no matter how long it has lasted. If it passes through several stages in a row
  instead, its length varies less from person to person. Then lasting waves are possible even in a single city.
  For three or more stages this goes back to Hethcote, Stech and van den Driessche (1981), as reported by
  Vassena, Avram and Adenane (2024, section 5; the original was not available to us). Gonçalves, Abramson and
  Gomes (2010) study it numerically. The right panel of the figure shows an example.
- **Infection before symptoms, deaths from the disease, vaccination, migration, seasons and chance** are not in the
  models.
- **Constant rates.** The transmission rates do not react to the size of the epidemic.

## References

- G. Gatti, G. Como. *On the dynamic behavior of the network SIRS epidemic model.* [arXiv:2604.21065v2](https://arxiv.org/abs/2604.21065v2), 2026.
- X. Lin, J. W.-H. So. *Global stability of the endemic equilibrium and uniform persistence in epidemic models with subpopulations.* [J. Austral. Math. Soc. Ser. B 34 (1993), 282–295](https://doi.org/10.1017/S0334270000008900).
- H. Guo, M. Y. Li, Z. Shuai. *Global stability of the endemic equilibrium of multigroup SIR epidemic models.* Canadian Applied Mathematics Quarterly 14 (2006), 259–284.
- H. Guo, M. Y. Li, Z. Shuai. *A graph-theoretic approach to the method of global Lyapunov functions.* [Proc. Amer. Math. Soc. 136 (2008), 2793–2802](https://www.ams.org/proc/2008-136-08/S0002-9939-08-09341-6/).
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://www.journals.uchicago.edu/doi/10.1086/283144).
- Y. Muroya, Y. Enatsu, T. Kuniya. *Global stability for a multi-group SIRS epidemic model with varying population sizes.* [Nonlinear Analysis: Real World Applications 14 (2013), 1693–1704](https://doi.org/10.1016/j.nonrwa.2012.11.005).
- Y. Muroya, T. Kuniya. *Further stability analysis for a multi-group SIRS epidemic model with varying total population size.* [Applied Mathematics Letters 38 (2014), 73–78](https://doi.org/10.1016/j.aml.2014.07.005).
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40 (1981), 1–9](https://doi.org/10.1137/0140001).
- S. Gonçalves, G. Abramson, M. F. C. Gomes. *Oscillations in SIRS model with distributed delays.* [arXiv:0912.1250v3](https://arxiv.org/abs/0912.1250v3), 2010.
- N. Vassena, F. Avram, R. Adenane. *Finding bifurcations in mathematical epidemiology via reaction network methods.* [arXiv:2405.14576v2](https://arxiv.org/abs/2405.14576v2), 2024.
- Y. Muroya, T. Kuniya, Y. Enatsu. *Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection.* [Discrete Contin. Dyn. Syst. Ser. B 20 (2015), 3057–3091](https://doi.org/10.3934/dcdsb.2015.20.3057). Abstract only.
- D. Fan, P. Hao, D. Sun, J. Wei. *Global stability of multi-group SEIRS epidemic models with vaccination.* [Int. J. Biomath. 11 (2018), 1850006](https://doi.org/10.1142/S1793524518500067). Not read.
- G. Lu, Z. Lu. *Geometric approach to global asymptotic stability for the SEIRS models in epidemiology.* [Nonlinear Analysis: Real World Applications 36 (2017), 20–43](https://doi.org/10.1016/j.nonrwa.2016.12.005). Abstract only.
- Q. Tang, Z. Teng, X. Abdurahman. *A new Lyapunov function for SIRS epidemic models.* [Bull. Malays. Math. Sci. Soc. 40 (2017), 237–258](https://doi.org/10.1007/s40840-016-0315-5). Not read.
