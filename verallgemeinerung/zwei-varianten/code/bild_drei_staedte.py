"""Figure drei_staedte.png: example D (three cities, integer rates, all rates equal, T = 100). Float, only a simulation."""
import os
import matplotlib; matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.integrate import solve_ivp

def f(t, s, W, M, d):
    u, v, r = np.exp(s[:3]), np.exp(s[3:6]), s[6:]; x = 1-u-v-r
    return np.r_[x*(W@u)/u-1, x*(M@v)/v-1, u+v-d*r]
W = np.array([[3., 1, 1], [0, 2, 4], [3, 0, 1]]); M = np.array([[2., 6, 0], [0, 5, 2], [1, 0, 0]])
u = np.array([4, 6, 6])/1212; v = np.array([6, 4, 2])/1212; t = np.arange(0, 2601, 1.)
# start near the common equilibrium, variant 1 in city 1 raised by 30 percent
y = solve_ivp(f, (0, 2600), np.r_[np.log(u*[1.3, 1, 1]), np.log(v), 100*(u+v)], args=(W, M, .01), method='LSODA', rtol=1e-9, atol=1e-11, t_eval=t).y
Y = 100*np.exp(y[:6]); L = t > 1800
print('late min %', Y[:, L].min(1).round(3), 'late max %', Y[:, L].max(1).round(3))
plt.rcParams.update({'font.size': 11, 'axes.titlesize': 11, 'axes.labelsize': 11, 'legend.fontsize': 10, 'xtick.labelsize': 9, 'ytick.labelsize': 9,
                     'axes.spines.top': False, 'axes.spines.right': False, 'axes.titlelocation': 'left', 'legend.frameon': False})
fig, axs = plt.subplots(3, 1, figsize=(6.3, 5.6), sharex=True, sharey=True, layout='constrained')
for i, ax in enumerate(axs):
    ax.plot(t/52, Y[i], color='#1f5fa8', lw=1.8, label='Variante 1')
    ax.plot(t/52, Y[3+i], color='#c8611a', lw=1.8, ls=(0, (4, 1.5)), label='Variante 2')
    ax.set_title(f'Stadt {i+1}'); ax.set_ylim(-.04, 1.12); ax.set_xlim(-.5, 50.5); ax.set_yticks([0, .25, .5, .75, 1])
    ax.grid(axis='y', color='#dddddd', lw=.6); ax.set_axisbelow(True)
axs[1].set_ylabel('Infizierte (%)'); axs[2].set_xlabel('Jahre (Infektion dauert im Mittel 1 Woche)')
fig.legend(*axs[0].get_legend_handles_labels(), loc='outside lower center', ncols=2)
fig.savefig(os.path.join(os.environ.get('OUT', '.'), 'drei_staedte.png'), dpi=400, bbox_inches='tight')
