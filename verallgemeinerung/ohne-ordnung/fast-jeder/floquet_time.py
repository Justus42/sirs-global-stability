"""Second method for the stability: time stepping only, original SIRS variables, all 3Kn directions.
Map: run the time tau = period/n, then rotate back by one block. Prints how well the start is a fixed point, then n*log(eigenvalues).
usage: floquet_time.py start-file tau steps scratch-file   (needs /tmp/monodromy)"""
import subprocess
import sys
import numpy as np

src, tau, steps, out = sys.argv[1], float(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
L = open(src).read().split('\n')
K, n = map(int, L[0].split())
X = np.loadtxt(L[1+K:]).ravel()
N = 3*K*n


def write(p, X):
    with open(p, 'w') as o:
        o.write('\n'.join(L[:1+K])+'\n')
        np.savetxt(o, X.reshape(n, 3*K), fmt='%.17g')


write(out, X)
subprocess.run(['/tmp/monodromy', repr(tau), str(steps), out+'.bin'], stdin=open(out), check=True)
b = np.fromfile(out+'.bin')
Y, f, M = b[:N], np.roll(b[N:2*N], -3*K), b[2*N:].reshape(N, N)
s = np.abs(X)
print('steps %d: after tau the ring is the old one, rotated by one block, up to a relative error of %.2e' % (steps, np.abs(Y/X-1).max()), flush=True)
v = f/s
print('the direction of time is mapped to itself up to %.1e (tests the matrix)' % (np.abs((M@f-f)/s).max()/np.abs(v).max()))
w = np.linalg.eigvals(M*s/s[:, None])
w = w[np.argsort(-abs(w))][:40]
sg = n*np.log(w.astype(complex))
print('Floquet exponents per revolution (sigma; |mu| = exp Re sigma):')
for z in sg[:14]:
    print('  %+.6f %+.6fi   |mu| %.6f' % (z.real, z.imag, np.exp(z.real)))
