Programs for `pruefungen/pr-140.md`. Python 3 with numpy, scipy. Run in this folder, in this order:

    python3 model_exact.py                       # exact, 1 s
    python3 constants_exact.py                   # exact, 1 s
    python3 wave_conditions.py wave_start.npy    # 40 s, wave_start.npy is in pull request 140; writes /tmp/wave140.npz
    python3 wave_phase.py                        # 25 s
    python3 full_model.py                        # 70 s

Set `OMP_NUM_THREADS=1`. The first two are exact, the last three use floating point and prove nothing.
