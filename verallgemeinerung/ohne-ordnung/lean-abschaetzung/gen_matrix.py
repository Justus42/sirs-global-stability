"""Lean certificate for `sum_j |1 - A D|_ij <= 1/5` in every row i, D = derivative of the 401-dimensional fixed point
equation (from wave.npz), A = its approximate inverse. Integer matrices; every column of A is one natural number.
The kernel evaluates the check; `MatrixSound.lean.txt` proves that such a check bounds the entries.
usage: gen_matrix.py OUT.lean [bad]      (bad: one digit of A is wrong, the check has to fail)"""
import sys
import numpy as np

pd, pa, W, b = 22, 13, 52, 1 << 22               # binary places of D and A, bits per digit, shift of the entries of A
D = np.load('wave.npz')['D']
n = len(D)
w = np.r_[np.ones(200), np.full(200, .05), 1.]
D = D*w/w[:, None]
A = np.linalg.inv(D)
Di = [[int(x) for x in r] for r in np.rint(D*2.**pd)]
Ai = [[int(x) for x in r] for r in np.rint(A*2.**pa)]
E = -(np.array(Ai, object)@np.array(Di, object))
s = 1 << (pa+pd)
for i in range(n):
    E[i, i] += s
beta = int(abs(E).max())
q = (2*beta).bit_length()
assert abs(np.array(Ai, object)).max() < b
print('row sums of |1 - A D|: true %.3f, certified %.3f' % (float(abs(E).sum(1).max())/s, n*2**q/s))
if len(sys.argv) > 2:
    Ai[200][150] += 1 << 12
f = open(sys.argv[1], 'w')
p = lambda *a: print(*a, file=f)
groups = range(0, n, 20)
p('set_option maxRecDepth 100000')
for g in groups:
    p('def A%d : List Nat := [' % (g//20))
    p(',\n'.join('0x%x' % sum((Ai[i][k]+b) << (W*i) for i in range(n)) for k in range(g, min(g+20, n)))+']')
p('def A : List (List Nat) := ['+', '.join('A%d' % (g//20) for g in groups)+']')
for g in groups:
    p('def D%d : List (List (Nat × Nat) × List (Nat × Nat)) := [' % (g//20))
    p(',\n'.join('([%s], [%s])' % tuple(', '.join('(%d, %d)' % (k, sg*Di[k][j]) for k in range(n) if sg*Di[k][j] > 0)
                                       for sg in (1, -1)) for j in range(g, min(g+20, n)))+']')
U = sum(1 << (W*i) for i in range(n))
p(f'''
def col (k : Nat) : Nat := (A.getD (k / 20) []).getD (k % 20) 0
def comb : List (Nat × Nat) → Nat
  | [] => 0
  | (k, d) :: r => d * col k + comb r
def tot : List (Nat × Nat) → Nat
  | [] => 0
  | (_, d) :: r => d + tot r
def U : Nat := {hex(U)}
def M : Nat := {hex(((1 << W)-(1 << q))*U)}
def colOk (j : Nat) (c : List (Nat × Nat) × List (Nat × Nat)) : Bool :=
  let l := comb c.2 + ({b} * tot c.1 + {beta}) * U + 2^({pa+pd} + {W} * j)
  let r := comb c.1 + ({b} * tot c.2) * U
  Nat.ble r l && Nat.beq ((l - r) &&& M) 0
def allOk : Nat → List (List (Nat × Nat) × List (Nat × Nat)) → Bool
  | _, [] => true
  | j, c :: r => colOk j c && allOk (j + 1) r''')
for g in groups:
    p('theorem ok%d : allOk %d D%d = true := by decide +kernel' % (g//20, g, g//20))
p('#print axioms ok0')
