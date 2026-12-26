# Reviewer's programs for pull request 298

Numerics only, no proof. Report: [`../../pr-298.md`](../../pr-298.md) (German).

- `agespec.py`: age-structured SIRS/SEIRS models with optional stages and boosting. Collocation in age (Radau IIA nodes) gives a matrix; its eigenvalues are the growth rates. No code shared with the pull request.
- `mats.py`: contact matrices, built again from the raw data.
- `cases.py`, `smaller.py`: the single cases quoted in the report. `worst.py`, `contrast.py`: local searches for the least stable case.
- `replay.py`: all 2,000 random cases again. `profiles.py`: the 92 printed age profiles again. `simulate.py`: nonlinear simulation.
- `results/`: output. `version2.txt` rechecks the numbers of head `e608e83`.

Needs numpy and scipy, and two environment variables: `PR298` (the `code` directory of the pull request) and
`CONTACT_DATA` (POLYMOD and Mistry data; sources and checksums are in the pull request). The data are not included (CC BY-NC).
`replay.py`, `profiles.py`, `smaller.py` and `cases.py author` also call the programs of the pull request, to compare or to redraw the same matrix.
