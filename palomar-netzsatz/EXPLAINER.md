# Do epidemics in many cities settle, with two infectious stages and vaccination? Under conditions, yes

> **Draft of 23 December 2026. The scope of the statements is still open.** Text and proofs were written by an AI model
> (Claude Opus 5.6). Lean checks the proofs. No mathematician has read them.

## The question

An infection has two stages, and people can infect others in both. People recover from either stage or are vaccinated, and are
then immune for a while. Many cities infect each other. Does the epidemic settle at one level in every city?

This is the multi-group SAIRS model of Ottaviano, Sensi and Sottile ([arXiv:2202.02993](https://arxiv.org/abs/2202.02993)). The equations
are at the top of [`ChallengeNetworkSAIRS.lean`](../lean/ChallengeNetworkSAIRS.lean).

## The answer, and its conditions

If *R₀ > 1* and **every city satisfies condition (d) or (e)**, there is exactly one equilibrium with infection, it is stable, and every
solution that starts with somebody who can still infect others converges to it. Without the conditions the question is open to our knowledge.

The simplest case, for every vaccination rate, in every city:

1. immunity lasts at least as long as an infection, on average (*γ ≤ ω*, where *1/ω* is the mean duration of an infection);
2. recovery from the second stage is at least as fast as from the first, but not too much faster (*δ_A ≤ δ_I ≤ α + 2δ_A + μ*).

Condition (d) is weaker than these two. Condition (e) allows shorter immunity, but only for slower vaccination. The second point is the restrictive one. For which
diseases it holds is discussed, in German, in [`KRANKHEITEN.md`](KRANKHEITEN.md): it depends on how many people never develop
symptoms and how much sooner they stop being infectious.

## What was known

| Case, for *R₀ > 1* and several cities | Source |
|---|---|
| lifelong immunity, *γ = 0* | Theorem 14 of the paper; **not contained here** |
| *δ_A = δ_I*, *ν < δ_I*, and a condition on the equilibrium | Theorem 15 of the paper; contained here for *γ > 0*, without the condition on the equilibrium |
| first stage not infectious, vaccination | Fan, Hao, Sun and Wei 2018, conditions unknown to us |
| first stage not infectious, no vaccination | Thieme 1983, under restrictions unknown to us |
| *β_A ≠ β_I* and *δ_A ≠ δ_I* | called open in the paper; here a **partial** answer, under (d) or (e) |

In a limited search up to 23 December 2026 we found no such theorem for two infectious stages with different recovery rates. The gaps of
the search are listed in [`literatur/`](../literatur/2026-12-23_vermutung-15-netz-langsame-impfung.md) (German).

## Where the theorem stops

Not contained: *R₀ ≤ 1*; *δ_I < δ_A*; *γ = 0*; vaccination of the newborn; deaths from the disease; seasons, age groups, changing behaviour, chance;
and how long the settling takes. The theorem gives no advice on any measure, and in particular none on vaccination.

## To be written once the scope is fixed

How the proof works; who did what; references.
