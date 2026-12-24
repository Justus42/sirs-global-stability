# sirs-global-stability

Does an epidemic with waning immunity on a network always settle?

In the network SIRS model, people in connected populations become infected, recover, and slowly lose their
immunity. Gatti and Como ([arXiv:2604.21065](https://arxiv.org/abs/2604.21065)) conjecture that, above the
epidemic threshold, every outbreak converges to the same endemic equilibrium. This repository set out to prove
or refute that conjecture, with proofs in Lean 4.

**Status:** the repository contains complete Lean 4 proofs of the full threshold behaviour, for any number of
connected populations. If R0 ≤ 1 the infection dies out. If R0 > 1 there is exactly one endemic equilibrium, it is
stable, and every outbreak converges to it. The two main results are:

- **One theorem for several extensions at once** (`SIRS.Unified.thresholdTheorem`): births, different death rates for
  susceptible, infected and immune people, vaccination and saturating infection, under explicit conditions on the
  death rates. It contains the conjecture. Without any such condition convergence can fail: there is a network of 400
  cities with extreme death rates in which an infection never settles (`SIRS.Unified.Unordered.Counterexample.counterexample`).
- **Two stages of immunity, but not three** (`SIRS.ImmuneStages.thresholdTheorem`): without births and deaths, the
  result still holds if immunity is lost in two successive stages. With three stages it fails in general: there is an
  explicit example with a single population whose endemic equilibrium is not stable. According to
  the literature this boundary has long been known for a single population; only the network version might be new.

There are also Lean proofs for the basic model, for SIRS with births and deaths, for a latent period (SEIRS), for two
infectious stages under a condition on the recovery rates, and for any number of infectious stages that share one
recovery rate within each population. The proofs were written by AI and reviewed by separate
sessions of the same AI model. No mathematician has read them. For networks, no earlier proof of either result was
found, but important papers could not be read in full, so novelty is not established. For one population with two infectious
stages, others published Lean proofs dated 15 and 16 December 2026; they are listed in [`palomar/EXPLAINER.md`](palomar/EXPLAINER.md). See [`STATUS.md`](STATUS.md) (German).

## How this project works

The research is done by AI (Claude Opus 5.6): one coordinator and several parallel threads, following the
rules in [`PROTOKOLL.md`](PROTOKOLL.md) (German). Smaller contributions by other AI models are listed in
[`palomar/EXPLAINER.md`](palomar/EXPLAINER.md#who-did-what). The repository owner is a physician, not a mathematician.
He starts the project, sets the rules and decides what is published. No mathematician has checked the work.

It is also an experiment in how far such a project gets without human intervention. The criteria were fixed
before the start, and the outcome will be reported either way.

## License

Apache License 2.0
