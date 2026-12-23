"""Reads the numbers of the certificate directly from the Lean files (own reader, not generate.py)."""
import re
from pathlib import Path

HEX = re.compile(r'0x[0-9a-f]+')


def digits(N, w, n):
    out = [(N >> (w*i)) & ((1 << w) - 1) for i in range(n)]
    assert N >> (w*n) == 0, 'more digits than expected'
    return out


def load(folder):
    f = Path(folder)
    T = int(re.search(r'def T : ℕ := (\d+)', (f/'Check.lean').read_text()).group(1))
    waves = []
    for k in range(8):
        L = [int(x, 16) for x in HEX.findall((f/f'WaveData{k}.lean').read_text())]
        assert len(L) == 1200
        waves.append([dict(z=[d - (1 << 71) for d in digits(L[6*j], 72, 20)], q=[d - (1 << 71) for d in digits(L[6*j+1], 72, 15)])
                      for j in range(200)])
    starts = []
    for k in range(1, 9):
        L = [int(x, 16) for x in HEX.findall((f/f'Start{k}.lean').read_text())]
        assert len(L) == 400
        starts.append([[d - (1 << 38) for d in digits(x, 40, 30)] for x in L])   # row 2j: log z_j, 2j+1: 20 log P_j
    A = []
    for h in range(4):
        L = [int(x, 16) for x in HEX.findall((f/f'Inverse{h}.lean').read_text())]
        assert len(L) == 100
        A += [[d - (1 << 18) for d in digits(x, 48, 401)] for x in L]           # columns, pairs (j, 200 + j)
    end = (f/'InverseEnd.lean').read_text()
    last = [d - (1 << 18) for d in digits(int(HEX.search(end).group(), 16), 48, 401)]
    return dict(T=T, waves=waves, starts=starts, A=A, last=last)
