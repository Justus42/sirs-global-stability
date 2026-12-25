/* Independent floating-point simulation of the Block A 7-stage age-structured SIRS model.
 * Uses exact single-rate cohort advancement (and sub-stepped RK4 for the positive-rate OIK model).
 */
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

#define OMEGA 70
#define MAX_N 2000

static const double J_A = 0.0288207993082635;
static const double J_M = 0.3219074290681405;
static const double J_B = 3.8254489642190075;

static void stage_rates(double age, double *b, double *g, double *w, double *H) {
    *b = *g = *w = *H = 0.0;
    if (age < 20.0) { *b = 1.0 / 20.0; }
    else if (age < 21.0) { *g = 8.0; }
    else if (age < 22.0) { *b = 400.0; }
    else if (age < 23.0) { *w = 8.0; *H = 1.0 / 40.0; }
    else if (age < 24.0) { *g = 8.0; }
    else if (age < 44.0) { *b = 1.0 / 20.0; }
    else if (age < 70.0) { *H = 4.0 / 26.0; }
}

static inline void advance_single(double *s, double *i, double *r,
                                  double b, double g, double w, double J, double dt) {
    if (b > 0.0) {
        double f = exp(-b * J * dt);
        double ds = (*s) * (1.0 - f);
        *s -= ds; *i += ds;
    } else if (g > 0.0) {
        double f = exp(-g * dt);
        double di = (*i) * (1.0 - f);
        *i -= di; *r += di;
    } else if (w > 0.0) {
        double f = exp(-w * dt);
        double dr = (*r) * (1.0 - f);
        *r -= dr; *s += dr;
    }
}

static inline void advance_rk4(double *s, double *i, double *r,
                               double b, double g, double w, double J, double dt) {
    int nsub = (b > 10.0) ? 16 : 4;
    double h = dt / nsub;
    double sv = *s, iv = *i, rv = *r;
    for (int k = 0; k < nsub; k++) {
        double l1 = b * J * sv;
        double k1s = -l1 + w * rv, k1i = l1 - g * iv, k1r = g * iv - w * rv;

        double s2 = sv + 0.5*h*k1s, i2 = iv + 0.5*h*k1i, r2 = rv + 0.5*h*k1r;
        double l2 = b * J * s2;
        double k2s = -l2 + w * r2, k2i = l2 - g * i2, k2r = g * i2 - w * r2;

        double s3 = sv + 0.5*h*k2s, i3 = iv + 0.5*h*k2i, r3 = rv + 0.5*h*k2r;
        double l3 = b * J * s3;
        double k3s = -l3 + w * r3, k3i = l3 - g * i3, k3r = g * i3 - w * r3;

        double s4 = sv + h*k3s, i4 = iv + h*k3i, r4 = rv + h*k3r;
        double l4 = b * J * s4;
        double k4s = -l4 + w * r4, k4i = l4 - g * i4, k4r = g * i4 - w * r4;

        sv += h * (k1s + 2*k2s + 2*k3s + k4s) / 6.0;
        iv += h * (k1i + 2*k2i + 2*k3i + k4i) / 6.0;
        rv += h * (k1r + 2*k2r + 2*k3r + k4r) / 6.0;
    }
    *s = sv; *i = iv; *r = rv;
}

static void steady_profile(double J_const, double age, double *so, double *io, double *ro) {
    double dt = 1.0 / 200.0;
    double s = 1.0, i = 0.0, r = 0.0, a = 0.0;
    while (a + dt < age) {
        double b, g, w, H;
        stage_rates(a + 0.5 * dt, &b, &g, &w, &H);
        advance_single(&s, &i, &r, b, g, w, J_const, dt);
        a += dt;
    }
    double rem = age - a;
    if (rem > 0.0) {
        double b, g, w, H;
        stage_rates(a + 0.5 * rem, &b, &g, &w, &H);
        advance_single(&s, &i, &r, b, g, w, J_const, rem);
    }
    *so = s; *io = i; *ro = r;
}

static double run_sim(int steps_per_yr, double T, double b_floor,
                      const double *s0, const double *i0, const double *r0,
                      double cap_end, double cap_val,
                      double mult_end, double mult_val,
                      double *mean_i_out, double *min_V_cap_out, double *V_at_70_out) {
    int N = OMEGA * steps_per_yr;
    double dt = 1.0 / steps_per_yr;
    static double ba[MAX_N], ga[MAX_N], wa[MAX_N], Ha[MAX_N];
    static double s[MAX_N], i[MAX_N], r[MAX_N], sn[MAX_N], in_[MAX_N], rn[MAX_N];
    for (int k = 0; k < N; k++) {
        double age = (k + 0.5) * dt;
        stage_rates(age, &ba[k], &ga[k], &wa[k], &Ha[k]);
        if (b_floor > 0.0 && ba[k] < b_floor) ba[k] = b_floor;
        s[k] = s0[k]; i[k] = i0[k]; r[k] = r0[k];
    }
    int total_steps = (int)llround(T * steps_per_yr);
    double min_V_cap = 1e9;
    double V_at_70 = -1.0;

    for (int step = 0; step < total_steps; step++) {
        double t = step * dt;
        double V0 = 0.0;
        for (int k = 0; k < N; k++) V0 += Ha[k] * i[k];
        V0 *= dt;
        if (cap_end > 0.0 && t <= cap_end && V0 < min_V_cap) min_V_cap = V0;
        if (fabs(t - 70.0) < 0.5 * dt) V_at_70 = V0;

        double J0 = V0;
        if (t < cap_end && J0 > cap_val) J0 = cap_val;
        if (t < mult_end) J0 *= mult_val;

        /* Predictor */
        double Vp = 0.0;
        for (int k = 0; k < N; k++) {
            double sp, ip, rp;
            if (k == 0) {
                sp = 1.0; ip = 0.0; rp = 0.0;
                if (b_floor > 0.0) advance_rk4(&sp, &ip, &rp, ba[0], ga[0], wa[0], J0, 0.5*dt);
                else advance_single(&sp, &ip, &rp, ba[0], ga[0], wa[0], J0, 0.5*dt);
            } else {
                sp = s[k-1]; ip = i[k-1]; rp = r[k-1];
                if (b_floor > 0.0) {
                    advance_rk4(&sp, &ip, &rp, ba[k-1], ga[k-1], wa[k-1], J0, 0.5*dt);
                    advance_rk4(&sp, &ip, &rp, ba[k], ga[k], wa[k], J0, 0.5*dt);
                } else {
                    advance_single(&sp, &ip, &rp, ba[k-1], ga[k-1], wa[k-1], J0, 0.5*dt);
                    advance_single(&sp, &ip, &rp, ba[k], ga[k], wa[k], J0, 0.5*dt);
                }
            }
            Vp += Ha[k] * ip;
        }
        Vp *= dt;
        double J1 = Vp;
        if (t + dt < cap_end && J1 > cap_val) J1 = cap_val;
        if (t + dt < mult_end) J1 *= mult_val;
        double Jm = 0.5 * (J0 + J1);

        /* Corrector */
        for (int k = 0; k < N; k++) {
            double sp, ip, rp;
            if (k == 0) {
                sp = 1.0; ip = 0.0; rp = 0.0;
                if (b_floor > 0.0) advance_rk4(&sp, &ip, &rp, ba[0], ga[0], wa[0], Jm, 0.5*dt);
                else advance_single(&sp, &ip, &rp, ba[0], ga[0], wa[0], Jm, 0.5*dt);
            } else {
                sp = s[k-1]; ip = i[k-1]; rp = r[k-1];
                if (b_floor > 0.0) {
                    advance_rk4(&sp, &ip, &rp, ba[k-1], ga[k-1], wa[k-1], Jm, 0.5*dt);
                    advance_rk4(&sp, &ip, &rp, ba[k], ga[k], wa[k], Jm, 0.5*dt);
                } else {
                    advance_single(&sp, &ip, &rp, ba[k-1], ga[k-1], wa[k-1], Jm, 0.5*dt);
                    advance_single(&sp, &ip, &rp, ba[k], ga[k], wa[k], Jm, 0.5*dt);
                }
            }
            sn[k] = sp; in_[k] = ip; rn[k] = rp;
        }
        for (int k = 0; k < N; k++) { s[k] = sn[k]; i[k] = in_[k]; r[k] = rn[k]; }
    }
    double Vend = 0.0, Imean = 0.0;
    for (int k = 0; k < N; k++) { Vend += Ha[k] * i[k]; Imean += i[k]; }
    Vend *= dt; Imean /= N;
    if (mean_i_out) *mean_i_out = Imean;
    if (min_V_cap_out) *min_V_cap_out = min_V_cap;
    if (V_at_70_out) *V_at_70_out = V_at_70;
    return Vend;
}

static uint64_t rng_state = 20261225ULL;
static double rand_u(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return (double)(x >> 11) * (1.0 / 9007199254740992.0);
}

static const char *classify(double V) {
    if (fabs(V - J_A) < 1e-3) return "A";
    if (fabs(V - J_B) < 1e-3) return "B";
    return "OTHER";
}

int main(void) {
    const int SPY = 20;
    const int N = OMEGA * SPY;
    const double dt = 1.0 / SPY;
    static double s0[MAX_N], i0[MAX_N], r0[MAX_N];

    printf("=== BLOCK A: INDEPENDENT SIMULATION (C, FLOATING-POINT, dt=0.05 yr) ===\n");

    /* 1. Equilibria + infected fraction */
    double eqs[3] = {J_A, J_M, J_B};
    const char *names[3] = {"J_A", "J_M", "J_B"};
    for (int e = 0; e < 3; e++) {
        for (int k = 0; k < N; k++) steady_profile(eqs[e], (k + 0.5) * dt, &s0[k], &i0[k], &r0[k]);
        double im = 0.0;
        double V = run_sim(SPY, 200.0, 0.0, s0, i0, r0, 0, 0, 0, 1, &im, NULL, NULL);
        printf("Eq %s: V(200)=%.8f (target %.8f), diff=%.2e, mean_i=%.2f%%\n",
               names[e], V, eqs[e], fabs(V - eqs[e]), 100.0 * im);
    }

    /* 2. Perturbations around J_M */
    printf("\n--- Perturbations around J_M (T=1000 yr) ---\n");
    double epss[4] = {-1e-3, -1e-4, 1e-4, 1e-3};
    for (int j = 0; j < 4; j++) {
        for (int k = 0; k < N; k++) steady_profile(J_M + epss[j], (k + 0.5) * dt, &s0[k], &i0[k], &r0[k]);
        double V = run_sim(SPY, 1000.0, 0.0, s0, i0, r0, 0, 0, 0, 1, NULL, NULL, NULL);
        printf("  J_M %+.1e: V(1000)=%.8f -> %s\n", epss[j], V, classify(V));
    }

    /* 3. Uniform introductions */
    printf("\n--- Uniform initial states (s=1-p, i=p, r=0, T=600 yr) ---\n");
    double ps[10] = {0.001, 0.005, 0.01, 0.02, 0.03, 0.04, 0.05, 0.10, 0.25, 0.80};
    for (int j = 0; j < 10; j++) {
        double p = ps[j];
        for (int k = 0; k < N; k++) { s0[k] = 1.0 - p; i0[k] = p; r0[k] = 0.0; }
        double V = run_sim(SPY, 600.0, 0.0, s0, i0, r0, 0, 0, 0, 1, NULL, NULL, NULL);
        printf("  p=%.3f: V(600)=%.8f -> %s\n", p, V, classify(V));
    }

    /* 4. 40 random age-dependent starts (log-uniform scale in [1e-3, 1]) */
    printf("\n--- 40 random age-dependent initial states (T=600 yr) ---\n");
    int cA = 0, cB = 0, cO = 0;
    for (int trial = 0; trial < 40; trial++) {
        double scale = pow(10.0, -3.0 + 3.0 * rand_u());
        double sg[7], ig[7], rg[7];
        for (int b = 0; b < 7; b++) {
            double ii = scale * rand_u();
            double rr = (1.0 - ii) * rand_u();
            sg[b] = 1.0 - ii - rr; ig[b] = ii; rg[b] = rr;
        }
        for (int k = 0; k < N; k++) {
            int idx = (int)((k + 0.5) * dt / 10.0);
            if (idx > 6) idx = 6;
            s0[k] = sg[idx]; i0[k] = ig[idx]; r0[k] = rg[idx];
        }
        double V = run_sim(SPY, 600.0, 0.0, s0, i0, r0, 0, 0, 0, 1, NULL, NULL, NULL);
        if (fabs(V - J_A) < 1e-3) cA++;
        else if (fabs(V - J_B) < 1e-3) cB++;
        else cO++;
    }
    printf("  Endzustaende: A=%d, B=%d, OTHER=%d\n", cA, cB, cO);

    /* 5. Perturbed OIK model b_tilde = max(b, 1e-8) */
    printf("\n--- OIK-Model (b_tilde = max(b, 1e-8), T=300 yr) ---\n");
    double oik_ps[2] = {0.005, 0.20};
    for (int j = 0; j < 2; j++) {
        double p = oik_ps[j];
        for (int k = 0; k < N; k++) { s0[k] = 1.0 - p; i0[k] = p; r0[k] = 0.0; }
        double V = run_sim(SPY, 300.0, 1e-8, s0, i0, r0, 0, 0, 0, 1, NULL, NULL, NULL);
        printf("  OIK p=%.3f: V(300)=%.8f -> %s\n", p, V, classify(V));
    }

    /* 6. Satz 5: cap J <= 1/20 for 70 yr from J_B */
    printf("\n--- Satz 5: Deckel J <= 1/20 fuer 70 Jahre ab J_B ---\n");
    for (int k = 0; k < N; k++) steady_profile(J_B, (k + 0.5) * dt, &s0[k], &i0[k], &r0[k]);
    double minV = 0.0, V70 = 0.0;
    double Vend = run_sim(SPY, 250.0, 0.0, s0, i0, r0, 70.0, 0.05, 0, 1, NULL, &minV, &V70);
    printf("  min V(t) for 0<=t<=70: %.6f (claim >= 0.02)\n", minV);
    printf("  V(70)=%.6f (< 0.0365), V(250)=%.8f -> %s\n", V70, Vend, classify(Vend));

    /* 7. 70% reduction for 50, 100, 120 years */
    printf("\n--- 70%% Reduktion (Faktor 0.3) ab J_B (T=800 yr) ---\n");
    double durs[3] = {50.0, 100.0, 120.0};
    for (int j = 0; j < 3; j++) {
        double V = run_sim(SPY, 800.0, 0.0, s0, i0, r0, 0, 0, durs[j], 0.3, NULL, NULL, NULL);
        printf("  Dauer %.0f J.: V(800)=%.8f -> %s\n", durs[j], V, classify(V));
    }
    return 0;
}
