# Do epidemics in many cities settle, with two infectious stages and vaccination? Under one of three conditions, yes

> **Draft of 23 December 2026, not submitted.** Text and proofs were written by an AI model (Claude Opus 5.6). Lean checks the
> proofs. No mathematician has read them.

## The question

An infection has two stages, and people can infect others in both. People recover from either stage or are vaccinated, and are
then immune, for a while or for life. Many cities infect each other. Does the epidemic settle at one level in every city?

This is the multi-group SAIRS model of Ottaviano, Sensi and Sottile ([arXiv:2202.02993](https://arxiv.org/abs/2202.02993)). The equations
are at the top of [`ChallengeNetworkSAIRS.lean`](../lean/ChallengeNetworkSAIRS.lean).

## The answer

*R₀* is the basic reproduction number, with vaccination taken into account. All rates may differ between cities.

- **If *R₀ ≤ 1*, the infection dies out** from every start.
- **If *R₀ > 1*, there is exactly one equilibrium with infection**, and the state without infection is not stable.
- **If *R₀ > 1* and every city satisfies one of the following conditions**, that equilibrium is stable, and every solution that starts
  with somebody who can still infect others converges to it:
  1. *δ_A ≤ δ_I*: recovery from the second stage is at least as fast as from the first;
  2. *γ + ν ≤ δ_I*: loss of immunity and vaccination together are not faster than recovery from the second stage;
  3. *γ = 0*: immunity lasts for life.

Different cities may satisfy different conditions. The first two points need only the standing assumptions: no rate is negative, *α*, *δ_I + μ* and
*γ + μ* are positive, and an infection can get from every city to every city.

The first condition holds whenever the first stage is a latent period, because nobody recovers from it. The second one allows any first stage, but
limits the speed of vaccination. Published ranges for four diseases are discussed, in German, in [`KRANKHEITEN.md`](KRANKHEITEN.md).

## What was known

The paper takes *α, δ_A, δ_I, γ* equal in all groups.

| Case, for several cities unless stated | Source |
|---|---|
| one city, *R₀ > 1*, all rates | several public Lean proofs by others, older than ours, see below |
| *R₀ < 1*; without vaccination also *R₀ = 1* | Theorems 5 and 6 of the paper; contained here |
| *R₀ > 1*: exactly one equilibrium with infection | Theorem 9 of the paper; contained here |
| *R₀ > 1*, lifelong immunity, *γ = 0* | Theorem 14 of the paper; contained here for *μ > 0*, **not new for equal rates** |
| *R₀ > 1*, *δ_A = δ_I*, *ν < δ_I*, and a condition on the equilibrium | Theorem 15 of the paper; contained here without the last two conditions |
| first stage not infectious, vaccination | Fan, Hao, Sun and Wei 2018, conditions unknown to us |
| first stage not infectious, no vaccination | Thieme 1983, under restrictions unknown to us |
| *R₀ > 1*, *β_A ≠ β_I* and *δ_A ≠ δ_I* | called open in the paper; here a **partial** answer |

**One city.** In the public repository `lefttosolve-bio/left-to-solve-biology`, three accounts present complete Lean proofs of convergence for
all rates: CaseyRDolan ([769](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/769)), 0thomas ([1133](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1133)) and
bigdog69-lab ([989](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/989)). Their commits are dated 15 and 16 December 2026, about a week
before ours. We read the source text but did not compile or check the proofs, and we did not use them. The case of one city is therefore not
new here.

**Several cities.** In a limited search up to 23 December 2026 we found no such theorem for this model on networks with different recovery
rates and fading immunity. The gaps of the search are listed in [`literatur/`](../literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md) (German).

## What stays open

Convergence for *R₀ > 1* and several cities if some city has *δ_I < δ_A*, *γ > 0* and *γ + ν > δ_I*. There people recover faster from the
first stage than from the second, and immunity is very short or vaccination very fast. We know neither a proof nor a counterexample. For one
city no condition is needed, see above and our [separate entry](../lean/ChallengeSAIRS.lean).

Also not contained: vaccination of the newborn; deaths from the disease; seasons, age groups, changing behaviour, chance; and how long the
settling takes. The theorem gives no advice on any measure, and in particular none on vaccination.

## How to check it

[`ChallengeNetworkSAIRS.lean`](../lean/ChallengeNetworkSAIRS.lean) contains the definitions and the four statements and needs only Mathlib.
[`SolutionNetworkSAIRS.lean`](../lean/SolutionNetworkSAIRS.lean) repeats them, translates them to the library `SIRS` and proves them.
`lean/scripts/check.sh` compares the two files and checks the axioms.

## To be written after the review

How the proof works; who did what; references.
