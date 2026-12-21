import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

mp.mp.dps = 60

def SA_3qudit_mp(d, q, t, s):
    """Exact 60-digit evaluation of S_A(D_q^(d)^{⊗3}; |phi0>, |phi1>) for
    |phi0> = (|D_1^3> + t|D_3^3>)/sqrt(1+t^2), |phi1> = (|D_0^3> + s|D_2^3>)/sqrt(1+s^2).
    Uses exact block decomposition (ell = 0, 1, 2, 3) with Sylvester 2x2 solves via exact eigh/LU!
    Wait: for real symmetric A, B, M, solving (AX + XB)/2 = M directly by Gaussian elimination
    has zero eigendecomposition error!
    """
    d = mp.mpf(d); q = mp.mpf(q); t = mp.mpf(t); s = mp.mpf(s)
    a = 1 - q + q / d
    b = q / d
    g = 1 - q
    sq3 = mp.sqrt(3)

    def sylv(A, B, M):
        m = len(A); n = len(B)
        if m == 0 or n == 0:
            return mp.mpf(0)
        K = mp.zeros(m*n, m*n)
        rhs = mp.zeros(m*n, 1)
        for i in range(m):
            for j in range(n):
                r = i*n + j
                rhs[r] = M[i][j]
                for k in range(m):
                    K[r, k*n + j] += A[i][k] / 2
                for l in range(n):
                    K[r, i*n + l] += B[l][j] / 2
        X = mp.lu_solve(K, rhs)
        return sum(rhs[r] * X[r] for r in range(m*n))

    def sylv_pair(A, B, Moe, Meo):
        return sylv(A, B, Moe) + sylv(B, A, Meo)

    # Wait: verify A_sym, B_sym, M_oe_sym, M_eo_sym from exact algebra:
    # ell = 0: Sym
    A0s = [[a**3/3 + a*b**2*t**2 + 2*a*b**2/3 + 2*a*g**2/3, a*g**2*t],
           [a*g**2*t, a**3*t**2 + a*b**2]]
    B0s = [[a**2*b + b**3*t**2, b*g**2*t],
           [b*g**2*t, a**2*b*t**2 + 2*a**2*b/3 + b**3/3 + 2*b*g**2/3]]
    Moe0s = [[a**2*g + b**2*g*s*t, 2*a**2*g*s/3 + 2*b**2*g*s/3 + g**3*s/3],
             [g**3*t, a**2*g*s*t + b**2*g]]
    Meo0s = [[2*sq3*a*b*g*s/3, mp.mpf(0)],
             [2*sq3*a*b*g*s*t/3 + 2*sq3*a*b*g/3, 2*sq3*a*b*g*s/3]]
    # ell = 0: Std (2 copies, A_std and B_std are scalar * I_2!)
    a_std = a**3/3 + a*b**2*t**2 + 2*a*b**2/3 - a*g**2/3
    b_std = a**2*b*t**2 + 2*a**2*b/3 + b**3/3 - b*g**2/3
    c_oe = (-a**2*g*s - b**2*g*s + g**3*s) / 6
    c_eo = (-a*b*g*s*t - a*b*g) / 6
    # Frobenius norm^2 of M_oe_std = 8 c_oe^2; M_eo_std = 24 c_eo^2
    # Since (a_std + b_std)/2 * X = M => Tr(M^T X) = 2 ||M||_F^2 / (a_std + b_std)
    s0 = sylv_pair(A0s, B0s, Moe0s, Meo0s) + 2 * (8 * c_oe**2 + 24 * c_eo**2) / (a_std + b_std)

    # Wait: compute ell=1,2,3 directly from exact definition (fast & bug-free!)
    def apply_1(i, j, oi, oj):
        if oi != oj:
            return g if (i == oi and j == oj and oi < 2 and oj < 2) else mp.mpf(0)
        if i != j: return mp.mpf(0)
        if oi == 2: return b
        return a if i == oi else b

    def c0(x):
        w = sum(x)
        return (1/sq3) if w == 1 else (t if w == 3 else mp.mpf(0))
    def c1(x):
        w = sum(x)
        return mp.mpf(1) if w == 0 else (s/sq3 if w == 2 else mp.mpf(0))

    import itertools
    in_bits = list(itertools.product((0, 1), repeat=3))
    tot = s0
    for ell in (1, 2, 3):
        m = 3 - ell
        mult = mp.binomial(3, ell) * (d - 2)**ell
        basis = list(itertools.product((0, 1), repeat=m))
        odd = [bv for bv in basis if sum(bv) % 2 == 1]
        even = [bv for bv in basis if sum(bv) % 2 == 0]
        def entry(oi, oj, use_M=False):
            oi3 = oi + (2,)*ell; oj3 = oj + (2,)*ell
            val = mp.mpf(0)
            for bi in in_bits:
                w0i = c0(bi)
                if w0i == 0: continue
                for bj in in_bits:
                    wj = c1(bj) if use_M else c0(bj)
                    if wj == 0: continue
                    pr = mp.mpf(1)
                    for p in range(3):
                        f = apply_1(bi[p], bj[p], oi3[p], oj3[p])
                        if f == 0: pr = mp.mpf(0); break
                        pr *= f
                    if pr != 0: val += w0i * wj * pr
            return val
        A = [[entry(oi, oj, False) for oj in odd] for oi in odd]
        B = [[entry(oi, oj, False) for oj in even] for oi in even]
        Moe = [[entry(oi, oj, True) for oj in even] for oi in odd]
        Meo = [[entry(oi, oj, True) for oj in odd] for oi in even]
        tot += mult * sylv_pair(A, B, Moe, Meo)
    return tot / (1 + s**2)

def max_s_SA(d, q, t):
    """Exact max over s in R of SA_3qudit_mp(d, q, t, s) via 2x2 generalized eigenvalue problem!"""
    # Compute SA(d, q, t, s) * (1 + s^2) = u00 + 2 u01 s + u11 s^2 by 3 evaluations (s = 0, 1, -1)!
    v0 = SA_3qudit_mp(d, q, t, 0)         # u00
    vp = SA_3qudit_mp(d, q, t, 1) * 2     # u00 + 2 u01 + u11
    vm = SA_3qudit_mp(d, q, t, -1) * 2    # u00 - 2 u01 + u11
    u00 = v0
    u11 = (vp + vm) / 2 - v0
    u01 = (vp - vm) / 4
    # Max eigenvalue of [[u00, u01], [u01, u11]]
    tr = u00 + u11
    df = u00 - u11
    lam = (tr + mp.sqrt(df*df + 4*u01*u01)) / 2
    s_opt = (lam - u00) / u01 if abs(u01) > mp.mpf('1e-50') else mp.mpf(0)
    return lam, s_opt

def q1_mp(d):
    d = mp.mpf(d)
    return (3 + 2/d - mp.sqrt(1 + 12/d + 4/(d*d))) / 4

def opt_q3(d, t_init):
    d = mp.mpf(d)
    # Alternate bisecting q and golden-section maximizing t!
    def q_for_t(t):
        lo = q1_mp(d) * mp.mpf('0.9999')
        hi = mp.mpf(d) / (2 * (d + 1)) - mp.mpf('1e-12')
        if max_s_SA(d, lo, t)[0] < 1:
            lo = mp.mpf('0.2')
        for _ in range(180):
            mid = (lo + hi) / 2
            if max_s_SA(d, mid, t)[0] > 1:
                lo = mid
            else:
                hi = mid
        return (lo + hi) / 2
    # Start near t_init
    t = mp.mpf(t_init)
    step = mp.mpf('0.02')
    q = q_for_t(t)
    for it in range(14):
        # Grid / golden section around t maximizing S_A(d, q, t)
        a, b = t - step, t + step
        gr = (mp.sqrt(5) - 1) / 2
        c = b - gr * (b - a); e = a + gr * (b - a)
        fc = max_s_SA(d, q, c)[0]; fe = max_s_SA(d, q, e)[0]
        for _ in range(30):
            if fc < fe:
                a = c; c = e; fc = fe
                e = a + gr * (b - a); fe = max_s_SA(d, q, e)[0]
            else:
                b = e; e = c; fe = fc
                c = b - gr * (b - a); fc = max_s_SA(d, q, c)[0]
        t = (a + b) / 2
        q = q_for_t(t)
        step *= mp.mpf('0.25')
    _, s_opt = max_s_SA(d, q, t)
    return q, t, s_opt

# Sanity check vs Goel!
print("=== POLISHED 60-DIGIT OPTIMAL q_3(d) TABLE ===")
inits = [
    (2, '-0.0556578'),
    (3, '0.143283'),
    (4, '0.181498'),
    (5, '0.202863'),
    (6, '0.216646'),
    (8, '0.233603'),
    (10, '0.243758'),
    (20, '0.264462'),
    (50, '0.277502'),
    (100, '0.282027'),
    (1000, '0.286429'),
]
rows = []
for dd, ti in inits:
    q3, t3, s3 = opt_q3(dd, ti)
    q1 = q1_mp(dd)
    p3 = q3 * (dd*dd - 1) / (dd*dd)
    c3 = dd * (mp.mpf('0.5') - q3)
    c1 = dd * (mp.mpf('0.5') - q1)
    rows.append((dd, float(q1), float(q3), float(p3), float(c1), float(c3), float(t3), float(s3)))
    extra = ""
    if dd == 2:
        goel = mp.mpf('0.22139222157712458')
        extra = f" | diff vs Goel = {float(p3 - goel):+.3e}"
    print(f"d={dd:4d} | q1={mp.nstr(q1, 18)} | q3={mp.nstr(q3, 22)} | p3={mp.nstr(p3, 22)} | c1={mp.nstr(c1, 12)} | c3={mp.nstr(c3, 12)} | t={mp.nstr(t3, 12)} | s={mp.nstr(s3, 12)}{extra}", flush=True)

# Check fixed rational witness (t=2/7, s=-1) at small d=2,3,4,5 vs q1(d)
print("\n=== FIXED RATIONAL WITNESS (t=2/7, s=-1) vs q1(d) and q=1/2-0.992/d ===")
for dd in [2, 3, 4, 5, 6, 8, 10, 20, 50, 100, 1000]:
    sa_992 = SA_3qudit_mp(dd, mp.mpf('0.5') - mp.mpf('0.992')/dd, mp.mpf(2)/7, -1)
    sa_q1 = SA_3qudit_mp(dd, q1_mp(dd), mp.mpf(2)/7, -1)
    print(f"d={dd:4d} | S_A(1/2-0.992/d)={mp.nstr(sa_992, 16)} (>1? {sa_992>1}) | S_A(q1(d))={mp.nstr(sa_q1, 12)} (>1? {sa_q1>1})")

# Plot!
ds_plot = np.array([2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100, 200, 500, 1000], dtype=float)
def c_of(d, q): return d * (0.5 - q)
c_pirinen = np.full_like(ds_plot, 3.0)
c_q1 = np.array([float(dd * (mp.mpf('0.5') - q1_mp(int(dd)))) for dd in ds_plot])
c_nc = ds_plot / (2 * (ds_plot + 1))
# Compute q3 on ds_plot
c_q3 = []
t_guess = -0.055
for dd in ds_plot:
    q3, t3, _ = opt_q3(int(dd), str(t_guess))
    c_q3.append(float(dd * (mp.mpf('0.5') - q3)))
    t_guess = float(t3)
c_q3 = np.array(c_q3)

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(12.2, 4.8), dpi=180)
# Left: q_th(d) vs d
ax1.plot(ds_plot, 0.5 - 3.0/ds_plot, '--', color='#888888', lw=1.7, label=r'Pirinen (Dec 2026): $\frac{1}{2}-\frac{3}{d}$')
ax1.plot(ds_plot, 0.5 - c_q1/ds_plot, '-.', color='#1f77b4', lw=2.0, label=r'1-use $q_1(d)$')
ax1.plot(ds_plot, 0.5 - c_q3/ds_plot, '-o', color='#d62728', lw=2.2, ms=4.5, label=r'3-use parity-split W $q_3(d)$ (this work)')
ax1.plot(ds_plot, ds_plot/(2*(ds_plot+1)), ':', color='#2ca02c', lw=2.0, label=r'No-cloning upper bound $\frac{d}{2(d+1)}$')
ax1.set_xscale('log')
ax1.set_ylim(-0.05, 0.52)
ax1.set_xlim(1.8, 1200)
ax1.set_xlabel(r'Qudit dimension $d$')
ax1.set_ylabel(r'Depolarizing threshold $q$')
ax1.set_title('Qudit Depolarizing Capacity Thresholds')
ax1.grid(True, which='both', alpha=0.25)
ax1.legend(loc='lower right', fontsize=8.5)

# Right: rescaled constant c(d) = d * (1/2 - q(d)) (lower is better!)
ax2.axhline(1.0, color='#555555', ls='--', lw=1.4, label=r'$c = 1$ asymptotic barrier of $q_1(d)$')
ax2.axhline(0.9911464, color='#ff7f0e', ls=':', lw=1.7, label=r'Rational $(t=\frac{2}{7}, s=-1)$: $c^* \approx 0.991146$')
ax2.plot(ds_plot, c_q1, '-.', color='#1f77b4', lw=2.0, label=r'$d(\frac{1}{2}-q_1(d))$')
ax2.plot(ds_plot, c_q3, '-o', color='#d62728', lw=2.2, ms=4.5, label=r'$d(\frac{1}{2}-q_3(d))$ (this work)')
ax2.plot(ds_plot, c_nc, ':', color='#2ca02c', lw=2.0, label=r'No-cloning $c_{\mathrm{NC}}(d)=\frac{d}{2(d+1)}$')
ax2.set_xscale('log')
ax2.set_xlim(1.8, 1200)
ax2.set_ylim(0.30, 1.05)
ax2.set_xlabel(r'Qudit dimension $d$')
ax2.set_ylabel(r'Rescaled constant $c(d) = d(\frac{1}{2} - q(d))$  (lower is tighter)')
ax2.set_title('Breaking the $c = 1$ Barrier (Inset Zoom at Large $d$)')
ax2.grid(True, which='both', alpha=0.25)
ax2.legend(loc='lower right', fontsize=8.2)

# Inset zoom near c in [0.985, 1.003] for d in [150, 1100]
axins = ax2.inset_axes([0.52, 0.34, 0.44, 0.36])
ds_z = np.array([200, 500, 1000, 5000, 20000], dtype=float)
c_q1_z = np.array([float(dd * (mp.mpf('0.5') - q1_mp(int(dd)))) for dd in ds_z])
c_q3_z = []
tg = 0.285
for dd in ds_z:
    q3, t3, _ = opt_q3(int(dd), str(tg))
    c_q3_z.append(float(dd * (mp.mpf('0.5') - q3)))
    tg = float(t3)
axins.axhline(1.0, color='#555555', ls='--', lw=1.2)
axins.axhline(0.9911464, color='#ff7f0e', ls=':', lw=1.5)
axins.plot(ds_z, c_q1_z, '-.', color='#1f77b4', lw=1.7)
axins.plot(ds_z, c_q3_z, '-o', color='#d62728', lw=1.8, ms=3.5)
axins.set_xscale('log')
axins.set_ylim(0.980, 1.003)
axins.set_xlim(180, 25000)
axins.grid(True, which='both', alpha=0.25)
axins.set_title('Large-$d$ crossover below $c=1$', fontsize=7.5)
axins.tick_params(labelsize=7)

fig.tight_layout()
fig.savefig('qudit_depol_bounds.png', dpi=180)
print("Saved qudit_depol_bounds.png!")
