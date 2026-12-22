# sirs-global-stability

Does an epidemic with waning immunity on a network always settle?

In the network SIRS model, people in connected populations become infected, recover, and slowly lose their
immunity. Gatti and Como ([arXiv:2604.21065](https://arxiv.org/abs/2604.21065)) conjecture that, above the
epidemic threshold, every outbreak converges to the same endemic equilibrium. This repository tries to prove
or refute that conjecture, with proofs in Lean 4.

**Status:** the repository contains a complete Lean 4 proof of the conjecture, for any number of populations and
all rates (`SIRS.globalStabilityConjecture` in `lean/SIRS/Global/Main.lean`). It proves convergence; local stability
is not part of the Lean statement. The proof was written by AI and reviewed by a separate session of the same AI
model. No mathematician has read it. No earlier proof was found, but the literature search has gaps, so novelty is
not established. See [`STATUS.md`](STATUS.md) (German).

## How this project works

The research is done by AI (Claude Opus 5.6): one coordinator and several parallel threads, following the
rules in [`PROTOKOLL.md`](PROTOKOLL.md) (German). The repository owner is a physician, not a mathematician.
He starts the project, sets the rules and decides what is published. No mathematician has checked the work.

It is also an experiment in how far such a project gets without human intervention. The criteria were fixed
before the start, and the outcome will be reported either way.

## License

Apache License 2.0
