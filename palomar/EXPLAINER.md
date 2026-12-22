# When does an epidemic with fading immunity settle?

> **Draft, 22 December 2026.** The Lean proof of the full theorem exists, but its independent
> review is not finished, see "What is proved" below. The text was written by an AI model (Claude Opus 5.6). No mathematician has read it.

## The question

Some infections leave immunity that fades. People go round in a circle: susceptible, infected, immune,
susceptible again. Now take several cities that infect each other, each with its own recovery rate and its
own speed of losing immunity. Does the number of infected people settle at a fixed level, or can it swing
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
other one, possibly through other cities. Nothing else is assumed: any number of cities, any rates,
one-way connections allowed.

- **If *R₀ ≤ 1*, the disease dies out**, whatever the start.
- **If *R₀ > 1*, the disease stays, at one fixed level.** There is exactly one state in which the disease
  persists (the *endemic equilibrium*). Every start with at least one infected city converges to it.
- In both cases the final state is *stable*: a small disturbance stays small.

![Left: five very different starts in a network of three cities end at the same level. Middle: the function V falls along each of them. Right: with immunity lost in twenty stages instead of one, the infection returns in waves.](figure/figure.svg)

*Figure. Left: three cities in a one-way ring; infected fraction in city 1 for five starts. Middle: the
function V of the next section along the same five solutions. Right: a different model, not covered by the
theorem. One city, R₀ = 3, immunity lasts 20 times as long as the infection on average, but is lost in one
stage or in twenty. Time is measured in average infectious periods (left and middle: of city 1).
Numerical illustration, not part of the proof; made by [`figure/figure.py`](figure/figure.py).*

## Why it is true for *R₀ > 1*

The proof uses one function *V* of the state that behaves like height in a valley. It is zero at the
equilibrium, positive everywhere else, and it falls along every solution. A solution can then only end at
the bottom.

Write *x\*, y\*, z\** for the equilibrium. The function is

```
V = Σᵢ cᵢ [ (xᵢ − xᵢ* − xᵢ* ln(xᵢ/xᵢ*)) + (yᵢ − yᵢ* − yᵢ* ln(yᵢ/yᵢ*)) + yᵢ* (zᵢ ln(zᵢ/zᵢ*) − zᵢ + zᵢ*) ]
```

1. **Weights.** The numbers *cᵢ > 0* are chosen so that the matrix *cᵢ xᵢ\* Wᵢⱼ yⱼ\** has equal row and column
   sums. Then what one city gains from its neighbours and what they gain from it cancel in the total.
2. **The derivative splits.** With *h(a) = a − 1 − ln a* and *e(a) = a ln a − a + 1*, which are never
   negative, and with *s = x/x\**, *u = z/z\**, *v = y/y\**,

   ```
   V' = − Σᵢⱼ cᵢ xᵢ* Wᵢⱼ yⱼ* h(sᵢ vⱼ/vᵢ)
        − Σᵢ cᵢ γᵢ yᵢ* [ (1 − xᵢ) h(uᵢ/sᵢ) + (1 − xᵢ*) e(uᵢ) + xᵢ* e(sᵢ) ]
   ```

   Every term pushes *V* down. The sum is zero only at the equilibrium.
3. **No escape at the edge.** The logarithms keep *x* and *y* away from zero. They do not do this for *z*, so
   there the equation *z' = γy − δz* is used directly. The solution stays in a closed, bounded region
   inside, where *V* keeps falling until the equilibrium is reached.

The same function gives stability: close to the equilibrium *V* is small, and since it never grows, the
solution cannot leave.

The difficulty is the immune group. In all related work found so far it enters such a function as a square,
*(z − z\*)²*, and that needs extra conditions on the rates. Here it enters through *z ln(z/z\*) − z + z\**.

## Why it is true for *R₀ ≤ 1*

Here there is a positive number *vᵢ* for each city with *Σⱼ Wᵢⱼ vⱼ ≤ γᵢ vᵢ*. Look at the city where *yᵢ/vᵢ* is
largest. New infections there cannot make up for recoveries, because some people are infected or immune and
cannot be infected again. So this largest value falls, and it cannot stop above zero. Once the infection is
gone, immunity fades as well.

## What is proved, and what was known

| Statement | Known before | In Lean here |
|---|---|---|
| *R₀ ≤ 1*: the disease dies out, stably | yes, Gatti and Como, Theorem 2 | proof complete, review pending |
| *R₀ > 1*: the endemic equilibrium exists and is unique | yes, Gatti and Como, Corollary 1 | proved |
| *R₀ > 1*: it is stable | yes, Gatti and Como, Theorem 3 | proof complete, review pending |
| *R₀ > 1*: every start with an infection converges to it | for one city, and under extra conditions; in general conjectured by Gatti and Como | proved |
| The function *V* falls along every solution | first two groups of terms and the weights: known technique | proved |

"Proved" means: accepted by Lean, and the statement was compared with its plain-language form by a separate
session of the same AI model. "Review pending" means that this comparison is still missing.

**Is the convergence result new? Unknown.** A search on 22 December 2026 found no earlier proof. It did not
cover MathSciNet, zbMATH or Google Scholar, and some relevant papers could not be read.

**What the method takes from others.** Terms of the form *a − a\* − a\* ln(a/a\*)* go back to Volterra and were
used systematically by Goh. The choice of weights for models with several groups is due to Guo, Li and Shuai.
Muroya, Enatsu and Kuniya, and Muroya and Kuniya, proved convergence for related models with several groups
under conditions on the rates. The term for the immune group, with weight *y\**, was not found elsewhere.

## What it means for real epidemics

Within this model, neither differences between cities nor their connections can keep an epidemic swinging.
After an outbreak there may be further waves, but in the end they die down and a fixed level remains. If a real
infection keeps returning in waves of equal size, the reason must be something that this model leaves out,
such as seasons, births, changing behaviour, new variants, chance, or a more regular course of immunity.

The theorem does **not** say how long the settling takes, how large the first wave is, or what happens for a
particular disease. It gives no advice on any measure.

## Where the theorem stops

- **Immunity that ends after a more regular time.** In the model, a person's immunity can end at any moment
  with the same probability, no matter how long it has lasted. If it passes through several stages in a row
  instead, its length varies less from person to person. Then lasting waves are possible even in a single city.
  For three or more stages this goes back to Hethcote, Stech and van den Driessche (1981), as reported by
  Vassena, Avram and Adenane (2024, section 5; the original was not available to us). Gonçalves, Abramson and
  Gomes (2010) study it numerically. The right panel of the figure shows an example.
- **Births, deaths, a latent period, vaccination, seasons and chance** are not in the model.
- **Constant rates.** The transmission rates do not react to the size of the epidemic.

## References

- G. Gatti, G. Como. *On the dynamic behavior of the network SIRS epidemic model.* [arXiv:2604.21065v2](https://arxiv.org/abs/2604.21065v2), 2026.
- H. Guo, M. Y. Li, Z. Shuai. *Global stability of the endemic equilibrium of multigroup SIR epidemic models.* Canadian Applied Mathematics Quarterly 14 (2006), 259–284.
- H. Guo, M. Y. Li, Z. Shuai. *A graph-theoretic approach to the method of global Lyapunov functions.* [Proc. Amer. Math. Soc. 136 (2008), 2793–2802](https://www.ams.org/proc/2008-136-08/S0002-9939-08-09341-6/).
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://www.journals.uchicago.edu/doi/10.1086/283144).
- Y. Muroya, Y. Enatsu, T. Kuniya. *Global stability for a multi-group SIRS epidemic model with varying population sizes.* [Nonlinear Analysis: Real World Applications 14 (2013), 1693–1704](https://doi.org/10.1016/j.nonrwa.2012.11.005).
- Y. Muroya, T. Kuniya. *Further stability analysis for a multi-group SIRS epidemic model with varying total population size.* [Applied Mathematics Letters 38 (2014), 73–78](https://doi.org/10.1016/j.aml.2014.07.005).
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40 (1981), 1–9](https://doi.org/10.1137/0140001).
- S. Gonçalves, G. Abramson, M. F. C. Gomes. *Oscillations in SIRS model with distributed delays.* [arXiv:0912.1250v3](https://arxiv.org/abs/0912.1250v3), 2010.
- N. Vassena, F. Avram, R. Adenane. *Finding bifurcations in mathematical epidemiology via reaction network methods.* [arXiv:2405.14576v2](https://arxiv.org/abs/2405.14576v2), 2024.
