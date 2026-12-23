"""Shared helpers, written from the model equations (Delta = 0), not from the author's programs."""
import numpy as np
def derived(p):
    q = {k: np.asarray(v, float) for k, v in p.items()}
    q["r"] = q["g"]+q["d"]+q["a"]; q["e"] = q["d"]+q["x"]; q["al"] = q["a"]/q["d"]; q["q"] = q["g"]/q["e"]
    q["c"] = 1+q["al"]+q["q"]; q["R"] = q["b"]*q["t"]/q["r"]; q["N0"] = q["A"]/q["d"]; q["m"] = q["b"]*q["N0"]
    return q
def H(q, ph):
    ph = np.asarray(ph)[..., None]
    return (q["m"]*(q["R"]*(1+q["al"]*ph)/(1+q["c"]*q["R"]*ph)-1)).sum(-1)
def state(q, ph):
    I = q["N0"]*q["R"]*ph/(1+q["c"]*q["R"]*ph); R = q["q"]*I; return np.array([q["N0"]-q["c"]*I, I, R])
def rhs(q, y):
    S, I, R = y; N = y.sum(0); F = (q["b"]*I).sum()/(q["b"]*N).sum(); inc = q["b"]*q["t"]*S*F
    return np.array([q["A"]-inc-q["d"]*S+q["x"]*R, inc-q["r"]*I, q["g"]*I-q["e"]*R])
def roots(q):
    """all positive zeros of H through the polynomial sum_j m_j[R_j(1+a ph)-(1+c R ph)] prod_{k!=j}(1+c R ph)"""
    n = len(q["m"]); P = np.poly1d([0.])
    for j in range(n):
        t = np.poly1d([q["m"][j]*q["R"][j]*(q["al"][j]-q["c"][j]), q["m"][j]*(q["R"][j]-1)])
        for k in range(n):
            if k != j: t = t*np.poly1d([q["c"][k]*q["R"][k], 1])
        P = P+t
    z = P.roots; return np.sort(z[(abs(z.imag) < 1e-7*abs(z)) & (z.real > 0)].real)
def jac(q, y):
    n = y.shape[1]; J = np.zeros((3*n, 3*n))
    for k in range(3*n):
        z = y.astype(complex).ravel(); z[k] += 1e-30j; J[:, k] = rhs(q, z.reshape(3, n)).imag.ravel()/1e-30
    return J
KN = {"W":  dict(A=[1,80], d=[1,10], g=[5,5], x=[4,4], a=[20,500], b=[400,400], t=[13/40,1]),
      "W'": dict(A=[19511,117039], d=[1,1], g=[1,50], x=[2,1], a=[200,2000], b=[1500,1500], t=[2/5,1]),
      "B":  dict(A=[1,7], d=[1,1], g=[1,1], x=[3,3], a=[0,50], b=[40,40], t=[1/10,1]),
      "T":  dict(A=[1023,2332,195], d=[1,1,1], g=[2,5,100], x=[1,4,1], a=[0,50,0], b=[202]*3, t=[3/101,14/101,1])}
def B8(q): return q["r"]/4*(1.5/q["d"]+1/q["x"])*(1+q["R"]*(1+q["q"])/(1+q["q"]).min())
def x7(q): return np.minimum(q["al"], q["a"]/q["g"]*(1+q["x"]/q["d"]))
