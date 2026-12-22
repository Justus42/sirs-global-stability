# sirs-global-stability

Does an epidemic with waning immunity on a network always settle?

In the network SIRS model, people in connected populations become infected, recover, and slowly lose their
immunity. Gatti and Como ([arXiv:2604.21065](https://arxiv.org/abs/2604.21065)) conjecture that, above the
epidemic threshold, every outbreak converges to the same endemic equilibrium. This repository tries to prove
or refute that conjecture, with proofs in Lean 4.

**Status:** the repository contains complete Lean 4 proofs of the full threshold behaviour, for any number of
connected populations and all positive rates, in three models: the network SIRS model (`SIRS.thresholdTheorem`), SIRS with births and
deaths (`SIRS.Demography.thresholdTheorem`), and SEIRS, that is with a latent period
(`SIRS.Latency.thresholdTheorem`). If R0 ≤ 1 the infection dies out. If R0 > 1 there is exactly one endemic
equilibrium, it is stable, and every outbreak converges to it. The first theorem contains the conjecture. The proofs
were written by AI and reviewed by separate sessions of the same AI model. No mathematician has read them. No
earlier proof was found, but the literature search has gaps, so novelty is not established. See
[`STATUS.md`](STATUS.md) (German).

## How this project works

The research is done by AI (Claude Opus 5.6): one coordinator and several parallel threads, following the
rules in [`PROTOKOLL.md`](PROTOKOLL.md) (German). The repository owner is a physician, not a mathematician.
He starts the project, sets the rules and decides what is published. No mathematician has checked the work.

It is also an experiment in how far such a project gets without human intervention. The criteria were fixed
before the start, and the outcome will be reported either way.

## License

Apache License 2.0
