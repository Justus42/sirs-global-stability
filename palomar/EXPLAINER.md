# When does an epidemic with fading immunity settle?

> **Version of 23 December 2026.** The text and all proofs were written by an AI model (Claude Opus 5.6). The proofs
> are checked by Lean and were reviewed by separate sessions of the same AI model. No mathematician has read them.
> Who did what is listed [below](#who-did-what).

## The question

Some infections leave immunity that fades. People go round in a circle: susceptible, infected, immune,
susceptible again. Now take several cities that infect each other, each with its own rates. Does the number of
infected people settle at a fixed level, or can it swing up and down forever?

The simplest model of this circle is the *network SIRS model*. In city *i*, let *xᵢ*, *yᵢ*, *zᵢ* be the
susceptible, infected and immune people, as fractions of the city:

```
xᵢ' = δᵢ zᵢ − xᵢ Σⱼ Wᵢⱼ yⱼ        susceptible
yᵢ' = xᵢ Σⱼ Wᵢⱼ yⱼ − γᵢ yᵢ        infected
zᵢ' = γᵢ yᵢ − δᵢ zᵢ               immune
```

*γᵢ* is the recovery rate, *δᵢ* the rate at which immunity is lost, and *Wᵢⱼ* says how strongly city *j*
infects city *i*. Gatti and Como (2026) conjectured that this model always settles.

**Who asks this.** The question belongs to mathematical epidemiology and to dynamics on networks, where the cities are usually
called *groups*. For models with several groups it keeps coming up. Lin and So (1993) called it an outstanding open problem.
Tang, Teng and Jiang (2015) and Li and others (2026) prove convergence under additional conditions and leave open whether it
holds without them. If a model always settles, its long-term level follows from the equations of the equilibrium
alone, and not from how the infection started.

## The main theorem

The theorem covers a larger model. It adds, all at once:

- **births and deaths**, with separate death rates *μS*, *μI*, *μR* for susceptible, infected and immune people.
  The disease may kill, and the size of a city may change. People are born susceptible, at a constant rate;
- **vaccination** of susceptible people at rate *ν*, with a protection that fades like natural immunity;
- **saturation**: doubling the number of infected people may less than double the infections, but more infected people
  never cause fewer infections. Every pair of cities
  may have its own curve *g*.

```
xᵢ' = μSᵢ (1 − xᵢ) − νᵢ xᵢ + δᵢ zᵢ − xᵢ Σⱼ Wᵢⱼ gᵢⱼ(yⱼ)
yᵢ' = xᵢ Σⱼ Wᵢⱼ gᵢⱼ(yⱼ) − (γᵢ + μIᵢ) yᵢ
zᵢ' = γᵢ yᵢ + νᵢ xᵢ − (δᵢ + μRᵢ) zᵢ
```

Here *x*, *y*, *z* are measured in units of the normal size of the city, its equilibrium size without infection and vaccination. They are never negative. A city without births
keeps its size, so there *x + y + z = 1*. Only such states are considered below.

One number summarises the rates, the basic reproduction number *R₀*: how many people one infected person infects
at the start. For several cities it is the spectral radius (largest eigenvalue) of the matrix with entries
*x⁰ᵢ Wᵢⱼ / (γⱼ + μIⱼ)*, where *x⁰ᵢ* is the number of susceptible people without the disease. This number already
takes vaccination into account; in epidemiology such an *R₀* is often called the control reproduction number.

**What is assumed.**

1. The infection can travel from every city to every other one, in both directions, possibly through other cities.
   (For a single city: it can infect itself.)
2. *γ* and *δ* are positive; *ν* and *μS* may be zero.
3. Infected and immune people die at least as fast as susceptible people. Where people are vaccinated faster than
   they recover (*ν > γ*), the immune also die at most as fast as the infected.
4. A city without births has no deaths either.
5. Each curve *g* starts at 0 and never falls, *g(y)/y* never rises, and *g(y)/y* tends to 1 as *y* tends to 0. The last
   condition says that the initial slope is finite and positive; that it equals 1 only fixes the unit of *W*. Curves such as
   *√y* are excluded. Lean also requires *g* to be locally Lipschitz continuous. For *y ≥ 0* this follows
   from the other conditions, so it matters only for negative *y*, which never occur. Examples for *y ≥ 0*:
   *y*, *y/(1 + y)*, *min(y, 1)*.

All rates may differ from city to city, and city A may infect city B more strongly than the other way round. There may be any number of cities.

**What follows.**

- **If *R₀ ≤ 1*, the disease dies out**, whatever the start.
- **If *R₀ > 1*, the disease stays, at one fixed level.** There is exactly one state in which the disease
  persists (the *endemic equilibrium*). Every start with at least one infected city converges to it.
  Every start without any infection converges to the *disease-free state*, the equilibrium in which nobody is infected.
- In both cases the final state is *stable*: solutions that start close enough to it stay as close to it as one likes.
  For *R₀ > 1* the disease-free state is not stable.

The basic model is the special case without the additions. There, conditions 3 to 5 hold by themselves.
Only condition 1 remains, and *γ* and *δ* must be positive.

## Death rates in any order

Assumption 3 of the main theorem puts the three death rates in an order. A further theorem, `threshold_any_deaths`, drops it: in every city
with births, *μS*, *μI*, *μR* may be any positive numbers. The other assumptions stay. Then:

- **If *R₀ ≤ 1*, the disease still dies out**, whatever the start.
- **If *R₀ > 1*, there is still exactly one endemic equilibrium, and it is stable.** The disease-free state is not.
- **Every start with an infection converges to it, if each city satisfies one of two conditions.**
  - Condition (Z) concerns only the rates of the city. In words: it holds if **susceptible people die at most twice as fast** as
    infected and as immune people, and either vaccination is at most twice as fast as recovery (*ν ≤ 2γ*) or the immune die at most as
    fast as the infected. It follows from assumption 3 and holds in cities without births and deaths. So the main theorem is a special case.
  - Condition (B) concerns the endemic equilibrium. It says that the infection pressure there is small compared with the rates at which
    susceptible people are replaced. Without vaccination, and if *μS ≤ γ + μI + δ + μR*, it is enough that
    *δ z\* < 2 μS x\**: at the equilibrium, fewer than twice as many people return from immunity as susceptible people die.

If some city violates both, the theorem still says that solutions starting close to the equilibrium stay close. It does not say
that every solution with an infection converges to it.

**Without a condition, not every solution does.** The theorem `not_every_solution_settles` says: there is a network with positive death
rates, without vaccination and saturation (*ν = 0*, *g(y) = y*) and with *R₀ > 1*, in which some solution with an infection approaches no state at all.
In the proof this is a wave that runs forever round a ring of 400 cities. Five points limit the result:

- It refutes the assertion that *every* start with an infection converges. Whether *almost every* such start converges remains open. The proof gives one precisely chosen
  solution. It does not show that the wave is stable, or that starts near it also fail to converge.
- Computations suggest that not even almost every start converges. This is not proved. In a ring of 600 cities with *R₀* about 59 a wave was found that is stable:
  after small disturbances the solution returns to it. A second session confirmed this with other programs. The rates are still far from any real disease, and
  in the computed runs only starts close to the wave were drawn to it: after large disturbances most solutions ended at the equilibrium, and so did all starts chosen without knowing the wave. See the [report](../verallgemeinerung/ohne-ordnung/fast-jeder/BERICHT.md) (German).
  In a milder example with 800 cities and *R₀* about 30, computed numerically without a proof, the wave is unstable: after a disturbance all computed runs ended at the equilibrium.
- The rates in the proof are extreme. In half of the cities susceptible people die about 5·10⁶⁴ times as fast as the others, at the endemic equilibrium these
  cities are about 5·10³² times as large as without the infection, and *R₀* is about 5·10¹⁴. No real disease is like that.
- It shows that (Z) and (B) cannot be dropped without a replacement. It does not show that they are the best possible conditions. Where between them and such extreme
  rates convergence starts to fail is open.
- It does not touch the conjecture of Gatti and Como. In their model nobody is born or dies, and condition (Z) always holds.

## Several stages

In the main model a person is infected in one way and immune in one way. Three separate theorems allow stages. They
give the same conclusion, but without vaccination, saturation and deaths from the disease.

- **Any number of stages of infection.** Each stage may infect differently, and the course may branch or return. The
  restriction is that **the recovery rate is the same in all stages of a city**.
- **Two stages of infection, one after the other**, both possibly infectious. Direct recovery from the first stage
  is at most as fast as recovery from the second. A latent period, during which people are infected but not yet
  infectious, is a special case. The condition on recovery belongs to this proof, not to the result: a later theorem in this repository
  does without it and also allows vaccination, for equal birth and death rates in each city. It is not part of this entry, see
  the [detailed account](../verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md) (German).
- **Two stages of immunity, one after the other**, without births and deaths. For a single city this is known.

All three models keep some basic assumptions. No rate is negative, and immunity is lost at a positive rate. In the two models with
stages of infection, births and deaths have the same rate, which is equal for all people of a city, and the *next-generation matrix* is irreducible: the
infection can get from every city to every other one, counting all stages. With any number of stages, the fractions of the newly
infected that start in each stage add up to 1, and recovery has a positive rate. With two stages, the rate from the first to the second and
the recovery rate from the second are positive. In the model with stages of immunity, *W* is irreducible and all rates of recovery and of
passing through the stages are positive; the two stages may have different rates.

With several stages of infection, "a start with an infection" means that at least one person is in a stage from which
further infections are still possible, now or in a later stage. If all infected people are past that point, the infection
dies out even for *R₀ > 1*.

**With three stages this can fail.** This has been known since Hethcote, Stech and van den Driessche (1981). The last
theorem is a formal proof for one concrete example with a single city: *R₀ = 152/133 = 8/7*, there is
exactly one endemic equilibrium, and it is not stable. Some solutions that start as close to it as one likes move
away to a fixed distance. The same equations can be read as three stages of immunity, or as three stages of
infection of which only the first is infectious. The theorem does not say how far these solutions go or
whether they swing forever.

## What the models assume

- Nobody moves from one city to another. The cities only infect each other.
- Rates do not change with time. There are no seasons, and people do not change their behaviour, except as far as
  the saturation curves describe it.
- There is no chance. Real outbreaks with few cases can end by themselves; the models do not show this.

![Left: five very different starts in a network of three cities end at the same level. Middle: the function V falls along each of them. Right: with immunity lost in twenty stages instead of one, the infection returns in waves.](figure/figure.svg)

*Figure. Basic model. Left: three cities in a one-way ring; infected fraction in city 1 for five starts. Middle: the
function V of the next section along the same five solutions. Right: a different model, not covered by the
theorems. One city, R₀ = 3, immunity lasts 20 times as long as the infection on average, but is lost in one
stage or in twenty. Time is measured in average infectious periods (left and middle: of city 1).
Numerical illustration, not part of the proof; made by [`figure/figure.py`](figure/figure.py).*

## Why it is true for *R₀ > 1*

The proof uses one function *V* of the state that behaves like height in a valley. It is zero at the
equilibrium and positive at every other state in which every city has susceptible, infected and immune people. (Where one
of the three is missing, *ln 0* would appear in *V*, and nothing is claimed.) Take any solution that starts with an infection. Right after the
start all three are present in every city, and from then on *V* strictly decreases as long as the equilibrium is not
reached. A solution can then only end at the bottom.

**The building block.** For a quantity *q > 0* with equilibrium value *q\* > 0* let

```
G(q) = q − q* − q* ln(q/q*)
```

*G* is zero at *q = q\** and positive for every other *q > 0*, and it grows without bound when *q* approaches zero.

**The basic model.** Here

```
V = Σᵢ cᵢ [ G(xᵢ) + G(yᵢ) + yᵢ* G(zᵢ) ]
```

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
   the solution stays away from the edge, and *V* keeps falling towards zero, its value at the equilibrium.

**The main model.** If the size of a city can change, *V* needs one more term per city, for a weighted sum of *x*, *y* and *z*:

```
V = Σᵢ cᵢ [ G(xᵢ) + G(yᵢ) + wᵢ G(xᵢ + yᵢ + tᵢ zᵢ) + κᵢ G(zᵢ) ]
```

The weights *c* again cancel the exchange between the cities; saturation only helps in this step. What remains is one
inequality for each city by itself. The weights *t*, *w*, *κ* are chosen there. The choice depends on whether
vaccination is faster than recovery, and this is where assumption 3 is used. This inequality is the hardest step.

**Death rates in any order.** Near the equilibrium and under (B), the three terms for *x*, *x + y + t z* and *z* are replaced by a quadratic
function of the deviations from the equilibrium, under (B) with one more term in *x* alone. The reason why this works without any order: if more people
than at the equilibrium are infected per day, the number of susceptible people responds, on balance over time, by falling. Control
theory calls such a response *passive*. Under (Z) two terms of the function of the main model
change: the term for *x + y + t z* becomes a square, and the immune are compared not with the fixed value *z\**, but with a value
that moves with the other numbers. One also has to show that every solution
reaches a region in which this function works, and stays there.

**The solution that never settles.** Here the proof goes a different way. The network is a ring of 200 pairs of cities, and each city is infected only by the one before it.
The rates contain one very large number. If it grows without bound, the model turns into a simpler one with two slow quantities per pair. For that limit, an
approximate wave is given in exact numbers: about 14,000 lines, generated by a Python program that is not part of the proof. Lean's kernel evaluates them (`decide +kernel`)
and so bounds the error of the wave, its reaction to small changes, and an approximate inverse of the matrix that Newton's method needs. A fixed-point argument then gives a true solution of the full model that looks, after a fixed time,
exactly as at the start, only moved on by one pair. It returns again and again and is not constant, so it approaches no state.

**Any number of stages.** Each stage gets as its weight the number of infections that a person in this stage will
still cause on average. People in different stages then become comparable. Because everybody in a city recovers at the
same rate, the immune part of the model does not notice the stages at all.

**Two stages of infection.** *V* again has a term *G* for every fraction. It also has a logarithmic term that couples the two
stages of a city. This term vanishes if people recover at the same rate in both stages.

**Two stages of immunity.** *V* has one term *G* for each of the four fractions of a city, with weights taken from
the equilibrium. The work lies again in one inequality for each city by itself.

## Why it is true for *R₀ ≤ 1*

In the basic model there is a positive number *vᵢ* for each city with *Σⱼ Wᵢⱼ vⱼ ≤ γᵢ vᵢ*. Look at the city
where *yᵢ/vᵢ* is largest. New infections there cannot make up for recoveries, because some people are infected or
immune and cannot be infected again. So this largest value falls, and it cannot stop above zero. Once the
infection is gone, immunity fades as well. In the main model the same idea works with the largest of five suitable
quantities per city. Assumption 3 is used here too, to choose them. Without it one takes a weighted sum over the cities, of *y* and
a quadratic function of the deviations from the disease-free state. With any number of stages one follows instead the number of infections still to come,
which can only fall.

## What the proof adds to known parts

For the basic model, *V* is put together from known parts: the terms *G* and the weights *cᵢ* (sources [below](#what-is-proved-and-what-was-known)).
What had to be shown is that they fit together on every strongly connected network and for all positive rates. The weight
*yᵢ\** of the immune term achieves this, and the convergence conjectured by Gatti and Como follows.

For the main model this is not enough for our proof. Step 2 uses that *x + y + z* stays equal to 1, which fails when births and
different death rates change the size of a city. The function therefore has a fourth term per city, *G(x + y + t z)*. The weights
*cᵢ* still reduce the network to single cities, but for each city an inequality in three variables remains.
Finding *t*, *w* and *κ* for which it holds, for every vaccination rate and all death rates allowed by assumption 3, is the main work of the proof.

This describes the proof. It is not a claim that the result is new.

## What is proved, and what was known

Everything in the right column is accepted by Lean and was reviewed by a separate session of the same AI model, which compared the
statement with its plain-language form.

| Statement | Known before | Here |
|---|---|---|
| Basic model: solutions exist and are unique; *R₀ ≤ 1*; for *R₀ > 1* the equilibrium exists, is unique and stable | yes, Gatti and Como (2026) | `threshold_basic` |
| Basic model, *R₀ > 1*: every start with an infection converges | for one city; for several under extra conditions. In general conjectured by Gatti and Como | `threshold_basic` |
| Basic model: the function *V* | *G(x)*, *G(y)* and the weights *c*: known technique. *G(z)*: known for one population (d'Onofrio and others 2019) | `lyapunov_basic` |
| Main model, one city | with births and deaths from the disease: yes (Thieme and van den Driessche 1999). With a continuously differentiable infection function, positive starts and *ν < γ(μS + μR)/(μI + μR)*: yes (Tang, Teng and Abdurahman 2017, Corollary 3.1; without vaccination there is no bound), and there without any order of the death rates, which `threshold` needs. A related theorem with vaccination: Lahrouz and others 2012 (abstract only; the vaccination may enter differently, see below) | `threshold`, under assumption 3 |
| Main model, several cities | under extra conditions (Tang, Teng and Jiang 2015; Muroya and others 2013, 2014; Li and others 2026). A related model with a latent stage: Luo and others 2021, see below | `threshold`, `lyapunov` |
| Death rates in any order, one city | under the same bound on vaccination and with a continuously differentiable infection function: yes (Tang, Teng and Abdurahman 2017), even without (Z) or (B) | contained in `threshold_any_deaths`, for *R₀ > 1* convergence under (Z) or (B) |
| Death rates in any order, several cities | Equilibrium unique and stable for *R₀ > 1*: with one death rate per city yes (Hethcote and Thieme 1985, as reported by Lin and So 1993); with different ones **possibly** in Thieme 1985, which we could not read. *R₀ ≤ 1*, and convergence if susceptible people die faster than others: no proof found. Tang, Teng and Jiang (2015) ask about the latter | `threshold_any_deaths` |
| Death rates in any order: some infected start does not converge | no such example found for several groups with constant rates and infection proportional to *x y*. Similar behaviour in other models: yes, see below | `not_every_solution_settles` |
| Any number of infection stages, same recovery rate | not searched thoroughly; none found in this generality. Two stages, several groups, under extra conditions: Ottaviano, Sensi and Sottile 2023 | `threshold_stages` |
| Two infection stages | one city, *R₀ > 1*: yes, in Lean proofs by others, see below. Latent period, one city: Lu and Lu 2017. For one city without direct recovery from the first stage stated by Nyamoradi and others 2026. Several cities with a latent period: with births, extinction for *R₀ ≤ 1* and existence of the equilibrium for *R₀ > 1*: yes (Luo and others 2021, see below). Its stability: unclear, see Fan and others 2018. Several cities, equal recovery rates in both stages, under extra conditions: Ottaviano, Sensi and Sottile 2023 | `threshold_two_stages` |
| Two immune stages, one city | yes, even with births and deaths (Stech and Williams 1981; Thieme and van den Driessche 1999) | contained in `threshold_immune_stages` |
| Two immune stages, several cities | no proof found | `threshold_immune_stages` |
| Three stages can be unstable | **yes, known since 1981** (Hethcote, Stech and van den Driessche) | formal proof of an example, `three_stages_unstable` |

**Is any of this new? Unknown.** For one population, corresponding theorems are known. For several cities (in the literature: *groups*) we know proofs only
under additional conditions or for special couplings. "No proof found" does not mean "new". The question is old: Lin and So called it an outstanding open problem in
1993, for a model with births that contains the basic one. A search on 22 and 23 December 2026 found no earlier proof of the main theorem that we
could read. But it did not cover MathSciNet or Google Scholar, zbMATH only by title, and these papers matter:

- **Luo, Zhang, Teng and Zheng (2021)** study a related multi-group model with diffusion, nonlinear incidence, temporary immunity and a latent stage (SEIRS), without
  vaccination. We have read the full text. For *R₀ > 1* their global stability theorem (Theorem 7) assumes permanent immunity and a strict condition on the infection
  function, which infection proportional to *I* does not satisfy. Our theorems require that immunity is lost, so it does not contain them. With temporary immunity they show for
  *R₀ > 1* that the infection persists and that there is at least one equilibrium with infection. For *R₀ ≤ 1* they state extinction, also with temporary immunity, if susceptible people die at most
  as fast as the others and all four classes diffuse equally fast, for starts with *Sᵢ ≤ Sᵢ⁰*, the level without infection. In our model with two stages this level is 1 and *xᵢ ≤ 1*
  always holds, so the restriction excludes no start there. By our reading, the statements for *R₀ ≤ 1* and on existence cover part
  of `threshold_two_stages`, namely for a latent period with births. We did not recalculate the proofs.
- **Lahrouz, Omari, Kiouach and Belmaâti (2012)** prove global stability for one population with vaccination. We know only the abstract.
  An outside reading by ChatGPT (Dot) of the publisher's preview reports that a fraction of the newborn is vaccinated there, while in our model susceptible people are vaccinated at
  a constant rate. We could not check this either, and do not know how far the two theorems overlap.
- **Tang, Teng and Jiang (2015)** study a more general model with several groups, births, deaths and nonlinear incidence. They prove
  global stability of the endemic equilibrium under an additional condition and pose as an open problem whether such a condition
  is needed. Our main theorem shows that it is not needed for infection proportional to the number of susceptible
  people, if immunity is lost at a positive rate and assumptions 3 and 5 hold. In that case their condition is
  *μSᵢ Sᵢ\* ≥ δᵢ Rᵢ\**. In their conclusion they ask whether the results still
  hold without both this condition and their assumption (6), that susceptible people do not die faster than the others. `threshold_any_deaths` gives a partial positive
  answer: they do if every city satisfies (Z) or (B), for example if susceptible people die at most twice as fast and vaccination is at most twice as fast as
  recovery. For infection proportional to *x y*, a case they name as an example, dropping both can destroy convergence from some infected starts: the network
  in the proof of `not_every_solution_settles` violates both. Strictly speaking, this does not settle their question as printed. Their hypothesis (H)
  requires *I/g(I)* to be strictly increasing, which excludes *g(I) = I*. Nor does it say what happens if only one of the two is dropped. `threshold_any_deaths` also does not cover infection that depends on the susceptible people in a nonlinear way.
- **Li, Wang, Jin, Yan and Zhao (2026)** study several groups whose contacts depend on the current group sizes. Without deaths from the
  disease they prove global stability of the endemic equilibrium under an additional condition, and they call the case without it
  unsolved. Our theorem does not settle their question. It applies only to the limiting system in which the group
  sizes are already constant, and we have not carried out the step back to their full model.
- **Nyamoradi, Allali and Ahmad (2026)** state global stability for one city with two infectious stages and no direct recovery from the
  first one. Their printed hypotheses do not cover infection proportional to *x y*, and the convergence of
  solutions is taken over from a paper on a different model.
- **Relatives of `not_every_solution_settles`.** A limited search found no such example for several groups with constant rates, infection proportional to *x y* and
  different death rates. The phenomenon as such is known. Scarabel, Coldwell and Cassidy (2025) find numerically, for one population, a stable equilibrium
  and next to it a stable oscillation; there infectiousness and immunity depend on the time since infection. Li, Song, Zhang and Zhou (2026, preprint)
  prove periodic solutions of an SIS model whose rates differ from place to place but not in time; there infected people move
  faster than susceptible ones. Oscillations caused by delays have been known for decades (Hethcote, Stech and van den Driessche 1981).
- **Fan, Hao, Sun and Wei (2018)** treat several populations with a latent period and vaccination, **Muroya, Kuniya and Enatsu
  (2015)** several populations with delays and relapse, **Yang, Draief and Yang (2017)** SIRS on network nodes. We could not
  read these three. They may contain parts of the results.

**Lean proofs by others.** A limited search of public Lean repositories, which ended on 24 December 2026, found no Lean proof of our theorems for
networks. It did find the following. We read the statements and parts of the source text, but did not compile or check these proofs and did not use them. The dates are those of the commits (UTC).

| Account | Date | What it treats | How it relates to this entry |
|---|---|---|---|
| CaseyRDolan ([769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769)) | 16 December 2026, proof on paper 15 December | two infection stages with vaccination, one city, *R₀ > 1* | covers `threshold_two_stages` for one city and *R₀ > 1* |
| 0thomas (proof: commit [51fa2e1](https://github.com/0thomas/left-to-solve-biology/commit/51fa2e1), statement: [1133](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133)) | 15 December 2026 | the same, for starts in the interior; builds on 769 | the same, for those starts |
| bigdog69-lab (proof: commit [59e1e76](https://github.com/bigdog69-lab/left-to-solve-biology/commit/59e1e76), statement: [989](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989)) | 15 December 2026 | the same, with births and for starts in the interior; builds on 769 | the same, for those rates and starts |
| bigdog69-lab ([a679fb5](https://github.com/bigdog69-lab/left-to-solve-biology/tree/a679fb5669446dd307d0e0d156aaabdb03e373df)) | 16 December 2026 | malaria: humans with waning immunity and mosquitoes, *R₀ > 1* | not contained: mosquitoes neither recover nor become susceptible again, and our theorems require both |
| akiezun ([58530](https://github.com/facebookresearch/atlas-lean/pull/58530)) | 18 December 2026 | several groups with lifelong immunity (Guo, Li and Shuai 2006), *R₀ > 1* | not contained, since immunity is lost in all our models |
| sntntHb ([repository](https://github.com/sntntHb/hlth-20760-sir-ph-epidemic-lean4)) | 17 December 2026 | one city, three *infection* stages: a numerical example violates the Hurwitz criterion | related to `three_stages_unstable`, which is about three *immune* stages |

The gaps of this search are listed in [`literatur/`](../literatur/2026-12-24_lean-repos.md) (German).

**What the method takes from others.** Terms of the form *G* go back to Volterra and were used systematically by
Goh. The choice of the weights *cᵢ* for models with several populations is due to Guo, Li and Shuai. For one
population, *G* was used for the immune people by d'Onofrio, Manfredi and Salinelli (2019). The idea of a sign condition on the response of the
susceptible, used in `threshold_any_deaths`, is also not new: for one population it goes back to Stech and Williams (1981) and was used by
Thieme and van den Driessche (1999). In the papers on several cities
that we could read, the immune enter as a square, *(z − z\*)²*, and the theorems need extra conditions.

## What it means for real epidemics

Within the main model and under the assumptions of the main theorem, neither differences between cities nor their connections, nor births, vaccination at a constant
rate, deaths or saturation can keep an epidemic swinging. After an outbreak there may be further waves, but in the
end they die down and a fixed level remains. If a real infection keeps returning in waves of equal size, the reason
must be something that this model leaves out, such as seasons, changing behaviour, new variants, chance, or a
course of infection or immunity that is more regular.

The wave of `not_every_solution_settles` is no such reason. It needs rates that no disease has, and in the milder example that was computed it disappears after any
computed disturbance.

The last point of the list, a more regular course, is where the stages come in. In the models, a person's immunity can end at any moment with the same
probability, no matter how long it has lasted. If it passes through several stages in a row, its length varies less
from person to person. In the model of the theorem, with two such stages every epidemic still settles. With three, the endemic
equilibrium can already be unstable. This alone does not prove lasting waves. For a
single city, both have been known since 1981: with one or two immune stages the equilibrium is globally stable, from three
stages on oscillations are possible (Hethcote, Stech and van den Driessche 1981; Stech and Williams 1981, both as reported by
Thieme and van den Driessche 1999; see also Vassena, Avram and Adenane 2024, section 5). What we prove here is that two stages also suffice on every
strongly connected network, with any positive rates. Gonçalves, Abramson
and Gomes (2010) study such oscillations with delay equations, numerically and by linearisation. The right panel of the figure shows an example with twenty stages.

The theorems do **not** say how long the settling takes, how large the first wave is, or what happens for a
particular disease. They give no advice on any measure, and in particular none on vaccination.

## Where the theorems stop

- **Stages together with vaccination, saturation or deaths from the disease**, and two immune stages with births. For two stages of
  infection with vaccination, without saturation and deaths from the disease, see the [later theorem](../verallgemeinerung/impfung-netz-alle-raten-lean/BEWEIS.md) in this repository (German), which is not part of this entry. If both stages have
  the same rates there, adding them gives a model with one stage. In this way that theorem also contains the main model with *g(y) = y* and equal
  death rates, for starts at the normal size of the city. This last step is an argument on paper, not checked in Lean.
- **Convergence for *R₀ > 1* if a city violates both (Z) and (B)**, for example some cases in which susceptible people die more than twice
  as fast as the others. For several cities it can fail, by `not_every_solution_settles`. Open are the exact
  limit and whether almost every start converges; computations suggest that this fails too. For a single city there is a proof on paper without (Z) and (B) in the repository (in German). Lean has not
  checked it, and it is not part of this entry.
- **Three or more stages in general.** There is no complete answer to which rates still settle.
- **Migration, seasons, changing behaviour and chance** are not in the models.

## Who did what

The main work was done by AI models.

- **Claude Opus 5.6** (Anthropic), in many parallel sessions of Claude Code: the functions *V*, the proofs on paper and in
  Lean, the literature search, the reviews of statements and proofs, and the texts.
- **Claude Opus 5.6** in a separate chat: drafts of the project rules, the goal and the preparatory work, proposals on
  further goals and on narrowing the results down, and the present abstract in the metadata.
- **Claude Sonnet 5.6** (Anthropic): review of one change to the scripts that check the Lean files.
- **Gemini 4 Neon** (Google): one of two literature reports, comments on an earlier version of the short German
  summary, and a reading of the title and the abstract only. It found missing assumptions; the abstract was then rewritten.
- **GPT 6.2 Sol** (OpenAI): the other literature report, and two readings before submission. The first covered the eight
  statements and these texts, but no proofs. The second checked the paper proof of the main theorem by its own calculation and
  numerical tests. It found no mathematical error, but gaps in the presentation, which were then filled; it has not read these additions. It did not read the
  paper proofs of the other theorems and did not check novelty. Neither reading ran Lean or read the Lean proofs. Both literature reports served as pointers and were checked against the
  original papers where these could be read.
- **ChatGPT (Dot)** (OpenAI, model version not known): a reading of the whole package before submission. It read the eight statements, the texts and part
  of the literature, built the Lean files and printed the axioms. It did not follow the proofs in full, and its comparison of statements and proofs
  could not run. It found no mathematical error and asked for more precise texts. In a second reading it covered the theorem `threshold_any_deaths`, which
  was added afterwards: its statement, its paper proof by its own calculation, the changed texts and the two papers by Tang and others. Of Luo and others it saw only the abstract and the preview. It found no error in the
  statement, and one step of the paper proof that lacked an explicit bound, which was then added. It did not run Lean, did not follow the Lean proof and did not read the other eight statements again.
- **Gemini 4 Neon** (Google) again: a second reading of the title and the abstract only, which were then revised.
- **ChatGPT (Dot)**, third reading: the theorem `not_every_solution_settles`, added after the readings above. It checked the statement and that it is compatible with
  `threshold_any_deaths`, recalculated the paper proof of the step from the limiting model to the full model, checked the numbers stored in the Lean proof with a program
  of its own, and read the changed texts and three cited papers. It found no mathematical error and asked for more precise texts. It followed
  the chain of Lean files but did not run Lean, and it did not check the nine earlier theorems again.
- **ChatGPT (Dot)**, fourth reading: only the comparison with Luo and others (2021), against the full text of that paper. It found the comparison correct and asked for
  the restriction on the starts, which was added. It did not run Lean.
- **Not read by any of the other models:** the changes made after these readings.
- **Justus Jeserigk**, a physician and not a mathematician, started the project, supplied several papers, decided on goals
  and decides on publication. No idea for a proof came from him.

## References

- G. Gatti, G. Como. *On the dynamic behavior of the network SIRS epidemic model.* [arXiv:2604.21065v2](https://arxiv.org/abs/2604.21065v2), 2026.
- X. Lin, J. W.-H. So. *Global stability of the endemic equilibrium and uniform persistence in epidemic models with subpopulations.* [J. Austral. Math. Soc. Ser. B 34 (1993), 282–295](https://doi.org/10.1017/S0334270000008900).
- H. Guo, M. Y. Li, Z. Shuai. *Global stability of the endemic equilibrium of multigroup SIR epidemic models.* Canadian Applied Mathematics Quarterly 14 (2006), 259–284.
- H. Guo, M. Y. Li, Z. Shuai. *A graph-theoretic approach to the method of global Lyapunov functions.* [Proc. Amer. Math. Soc. 136 (2008), 2793–2802](https://www.ams.org/proc/2008-136-08/S0002-9939-08-09341-6/).
- B. S. Goh. *Global stability in many-species systems.* [American Naturalist 111 (1977), 135–143](https://www.journals.uchicago.edu/doi/10.1086/283144).
- Y. Muroya, Y. Enatsu, T. Kuniya. *Global stability for a multi-group SIRS epidemic model with varying population sizes.* [Nonlinear Analysis: Real World Applications 14 (2013), 1693–1704](https://doi.org/10.1016/j.nonrwa.2012.11.005).
- Y. Muroya, T. Kuniya. *Further stability analysis for a multi-group SIRS epidemic model with varying total population size.* [Applied Mathematics Letters 38 (2014), 73–78](https://doi.org/10.1016/j.aml.2014.07.005).
- H. W. Hethcote, H. W. Stech, P. van den Driessche. *Nonlinear oscillations in epidemic models.* [SIAM J. Appl. Math. 40 (1981), 1–9](https://doi.org/10.1137/0140001).
- H. Stech, M. Williams. *Stability in a class of cyclic epidemic models with delay.* [J. Math. Biol. 11 (1981), 95–103](https://doi.org/10.1007/BF00275827). Known to us through other papers.
- H. R. Thieme, P. van den Driessche. *Global stability in cyclic epidemic models with disease fatalities.* [Fields Inst. Commun. 21 (1999), 459–472](https://doi.org/10.1090/fic/021/38).
- A. Lahrouz, L. Omari, D. Kiouach, A. Belmaâti. *Complete global stability for an SIRS epidemic model with generalized non-linear incidence and vaccination.* [Appl. Math. Comput. 218 (2012), 6519–6525](https://doi.org/10.1016/j.amc.2011.12.024). Abstract only.
- S. Ottaviano, M. Sensi, S. Sottile. *Global stability of multi-group SAIRS epidemic models.* [Math. Methods Appl. Sci. (2023)](https://doi.org/10.1002/mma.9303), [arXiv:2202.02993](https://arxiv.org/abs/2202.02993).
- H. W. Hethcote, H. R. Thieme. *Stability of the endemic equilibrium in epidemic models with subpopulations.* [Math. Biosci. 75 (1985), 205–227](https://doi.org/10.1016/0025-5564(85)90038-0). Not read.
- H. R. Thieme. *Local stability in epidemic models for heterogeneous populations.* Mathematics in Biology and Medicine, Lect. Notes Biomath. 57 (1985), 185–189. Not read.
- G. Röst, T. Tekeli. *Stability and oscillations of multistage SIS models depend on the number of stages.* [Appl. Math. Comput. 380 (2020), 125259](https://doi.org/10.1016/j.amc.2020.125259). Abstract only. One population, several stages of infection; generalises stability results for SIRS.
- S. Gonçalves, G. Abramson, M. F. C. Gomes. *Oscillations in SIRS model with distributed delays.* [arXiv:0912.1250v3](https://arxiv.org/abs/0912.1250v3), 2010.
- N. Vassena, F. Avram, R. Adenane. *Finding bifurcations in mathematical epidemiology via reaction network methods.* [arXiv:2405.14576v2](https://arxiv.org/abs/2405.14576v2), 2024.
- Y. Muroya, T. Kuniya, Y. Enatsu. *Global stability of a delayed multi-group SIRS epidemic model with nonlinear incidence rates and relapse of infection.* [Discrete Contin. Dyn. Syst. Ser. B 20 (2015), 3057–3091](https://doi.org/10.3934/dcdsb.2015.20.3057). Abstract only.
- D. Fan, P. Hao, D. Sun, J. Wei. *Global stability of multi-group SEIRS epidemic models with vaccination.* [Int. J. Biomath. 11 (2018), 1850006](https://doi.org/10.1142/S1793524518500067). Not read.
- G. Lu, Z. Lu. *Geometric approach to global asymptotic stability for the SEIRS models in epidemiology.* [Nonlinear Analysis: Real World Applications 36 (2017), 20–43](https://doi.org/10.1016/j.nonrwa.2016.12.005). Abstract only.
- Q. Tang, Z. Teng, X. Abdurahman. *A new Lyapunov function for SIRS epidemic models.* [Bull. Malays. Math. Sci. Soc. 40 (2017), 237–258](https://doi.org/10.1007/s40840-016-0315-5). One population.
- Q. Tang, Z. Teng, H. Jiang. *Global behaviors for a class of multi-group SIRS epidemic models with nonlinear incidence rate.* [Taiwanese J. Math. 19 (2015), 1509–1532](https://doi.org/10.11650/tjm.19.2015.4205).
- S. Li, Y. Wang, Z. Jin, X. Yan, X. Zhao. *Analysis of a multigroup SIRS model with structured mixing and disease-induced mortality factor.* [J. Appl. Math. Comput. 72 (2026), 212](https://doi.org/10.1007/s12190-026-02864-2).
- Y. Luo, L. Zhang, Z. Teng, T. Zheng. *Analysis of a general multi-group reaction–diffusion epidemic model with nonlinear incidence and temporary acquired immunity.* [Math. Comput. Simul. 182 (2021), 428–455](https://doi.org/10.1016/j.matcom.2020.11.002).
- F. Scarabel, H. Coldwell, T. Cassidy. *Genuine and spurious bistability in a simple epidemic model with waning immunity.* [arXiv:2511.09196](https://arxiv.org/abs/2511.09196), 2025. Read in parts.
- F. Li, P. Song, K. Zhang, M. Zhou. *Time-periodic solutions of an SIS epidemic model.* [arXiv:2610.29062](https://arxiv.org/abs/2610.29062), 2026. Preprint, read in parts.
- N. Nyamoradi, K. Allali, B. Ahmad. *Stability analysis of SAIR mathematical model with general incidence rates and temporary immunity.* [Comput. Methods Differ. Equ. 14 (2026), 908–918](https://doi.org/10.22034/cmde.2025.64267.2901).
- A. d'Onofrio, P. Manfredi, E. Salinelli. *Lyapunov stability of an SIRS epidemic model with varying population: ecological vs physical approaches.* [Far East J. Math. Sci. 117 (2019), 147–160](https://doi.org/10.17654/MS117020147).
- L. Yang, M. Draief, X. Yang. *Heterogeneous virus propagation in networks: a theoretical study.* [Math. Methods Appl. Sci. 40 (2017), 1396–1413](https://doi.org/10.1002/mma.4061). Abstract only.
