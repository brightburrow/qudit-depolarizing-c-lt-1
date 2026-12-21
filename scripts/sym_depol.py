import numpy as np
from math import comb, lgamma, exp, sqrt
from scipy.optimize import minimize

def log_comb(n, k):
    if k < 0 or k > n:
        return -1e300
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)

def cg_racah(s, r, N, a, c):
    """Exact <s/2, s/2-a; r/2, r/2-c | N/2, (s+r)/2-a-c>."""
    shift = (s + r - N) // 2
    m = a + c - shift
    if m < 0 or m > N or shift < 0 or (s + r - N) % 2 != 0 or N < abs(s - r):
        return 0.0
    k1 = shift
    k2 = a
    k3 = r - c
    k4 = (N - r + s) // 2 - a
    k5 = c - shift
    zlo = max(0, -k4, -k5)
    zhi = min(k1, k2, k3)
    if zlo > zhi:
        return 0.0
    t1 = shift
    t2 = (s + N - r) // 2
    t3 = (r + N - s) // 2
    t4 = (s + r + N) // 2 + 1
    lpref = 0.5 * (
        np.log(N + 1.0)
        + lgamma(t1 + 1) + lgamma(t2 + 1) + lgamma(t3 + 1) - lgamma(t4 + 1)
        + lgamma(N - m + 1) + lgamma(m + 1)
        + lgamma(s - a + 1) + lgamma(a + 1)
        + lgamma(r - c + 1) + lgamma(c + 1)
    )
    terms = []
    max_lt = -1e300
    for z in range(zlo, zhi + 1):
        lt = -(lgamma(z + 1) + lgamma(k1 - z + 1) + lgamma(k2 - z + 1)
               + lgamma(k3 - z + 1) + lgamma(k4 + z + 1) + lgamma(k5 + z + 1))
        terms.append((-1 if (z % 2) else 1, lt))
        if lt > max_lt:
            max_lt = lt
    return sum(sg * exp(lt - max_lt) for sg, lt in terms) * exp(lpref + max_lt)

def sym_mult(k, N):
    if N < 0 or N > k or (k - N) % 2 != 0:
        return 0
    j = (k - N) // 2
    return comb(k, j) - (comb(k, j - 1) if j >= 1 else 0)

class SymDepolChannel:
    """Exact Schur-Weyl representation of D_eta^{otimes k} on L(Sym^k(C^2))."""
    def __init__(self, k, eta):
        self.k = k
        self.eta = eta
        self.N_list = list(range(k, -1, -2))
        self.mult = {N: sym_mult(k, N) for N in self.N_list}
        self.sr_data = []
        for s in range(k + 1):
            ws = comb(k, s) * (eta ** s) * ((0.5 * (1.0 - eta)) ** (k - s))
            if ws < 1e-22:
                continue
            Ls = []
            for t in range(k - s + 1):
                mat = np.zeros((s + 1, k + 1), dtype=np.float64)
                for a in range(s + 1):
                    u = a + t
                    if 0 <= u <= k:
                        mat[a, u] = exp(0.5 * (log_comb(s, a) + log_comb(k - s, t) - log_comb(k, u)))
                Ls.append(mat)
            cgs = []
            for r in range(k - s, -1, -2):
                mr = sym_mult(k - s, r)
                if mr == 0:
                    continue
                wr = ws * mr
                for N in self.N_list:
                    if N < abs(s - r) or N > s + r or (s + r - N) % 2 != 0:
                        continue
                    wr_N = wr / self.mult[N]
                    shift = (s + r - N) // 2
                    C_mats = []
                    for c in range(r + 1):
                        d_off = c - shift
                        D = np.zeros((N + 1, s + 1), dtype=np.float64)
                        for a in range(s + 1):
                            m = a + d_off
                            if 0 <= m <= N:
                                D[m, a] = cg_racah(s, r, N, a, c)
                        C_mats.append(D)
                    cgs.append((N, wr_N, C_mats))
            self.sr_data.append((s, Ls, cgs))

    def apply(self, M):
        out = {N: np.zeros((N + 1, N + 1), dtype=M.dtype) for N in self.N_list}
        for s, Ls, cgs in self.sr_data:
            Y = np.zeros((s + 1, s + 1), dtype=M.dtype)
            for Lt in Ls:
                Y += Lt @ M @ Lt.T
            for N, wr, C_mats in cgs:
                acc = np.zeros((N + 1, N + 1), dtype=M.dtype)
                for D in C_mats:
                    acc += D @ Y @ D.T
                out[N] += wr * acc
        return out

    def SA_pair(self, c0, c1):
        c0 = c0 / np.linalg.norm(c0)
        c1 = c1 - np.vdot(c0, c1) * c0
        c1 = c1 / np.linalg.norm(c1)
        rho0_blocks = self.apply(np.outer(c0, c0.conj()))
        M_blocks = self.apply(np.outer(c0, c1.conj()))
        tot = 0.0
        for N in self.N_list:
            blk = 0.5 * (rho0_blocks[N] + rho0_blocks[N].conj().T)
            ev, evec = np.linalg.eigh(blk)
            ev = np.maximum(ev, 0.0)
            Me = evec.conj().T @ M_blocks[N] @ evec
            denom = ev[:, None] + ev[None, :]
            tot += self.mult[N] * float(np.sum(2.0 * np.abs(Me) ** 2 / np.maximum(denom, 1e-300)))
        return tot

    def max_SA_for_c(self, c, return_c1=False):
        c = c / np.linalg.norm(c)
        rho0_blocks = self.apply(np.outer(c, c.conj()))
        eig_data = {}
        for N, blk in rho0_blocks.items():
            blk = 0.5 * (blk + blk.conj().T)
            ev, evec = np.linalg.eigh(blk)
            ev = np.maximum(ev, 0.0)
            inv_sd = np.sqrt(2.0 * self.mult[N] / np.maximum(ev[:, None] + ev[None, :], 1e-300))
            eig_data[N] = (evec, inv_sd)
        k1 = self.k + 1
        e0 = np.zeros(k1, dtype=complex); e0[0] = 1.0
        v = c - (np.exp(1j * np.angle(c[0])) if abs(c[0]) > 1e-12 else 1.0) * e0
        if np.linalg.norm(v) < 1e-12:
            U_comp = np.eye(k1, dtype=complex)[:, 1:]
        else:
            v = v / np.linalg.norm(v)
            U_comp = (np.eye(k1, dtype=complex) - 2.0 * np.outer(v, v.conj()))[:, 1:]
        cols = []
        for j in range(k1 - 1):
            blks = self.apply(np.outer(c, U_comp[:, j].conj()))
            parts = []
            for N in self.N_list:
                evec, inv_sd = eig_data[N]
                Me = evec.conj().T @ blks[N] @ evec
                parts.append((Me * inv_sd).ravel())
            cols.append(np.concatenate(parts))
        V = np.column_stack(cols)
        G = V.conj().T @ V
        G = 0.5 * (G + G.conj().T)
        vals, vecs = np.linalg.eigh(G)
        if return_c1:
            return float(vals[-1]), U_comp @ vecs[:, -1]
        return float(vals[-1])

    def trace_check(self, c):
        c = c / np.linalg.norm(c)
        blks = self.apply(np.outer(c, c.conj()))
        return sum(self.mult[N] * float(np.real(np.trace(blks[N]))) for N in self.N_list)

if __name__ == "__main__":
    p_ref = 0.22139222157712458
    eta_ref = 1.0 - 4.0 * p_ref / 3.0
    print("=== VERIFY SymDepolChannel ===")
    for k in [1, 3, 4, 5]:
        ch = SymDepolChannel(k, eta_ref)
        rng = np.random.default_rng(k)
        c = rng.standard_normal(k + 1)
        print(f"  k={k}: trace={ch.trace_check(c):.15f}")
    # Check k=3 rot_c!
    ch3 = SymDepolChannel(3, eta_ref)
    rot_c = np.array([0.0, 0.998455, 0.0, -0.055568])
    print(f"  k=3 |D1^3>: {ch3.max_SA_for_c(np.array([0.,1.,0.,0.])):.12f} (expect 0.999992226829)")
    print(f"  k=3 rot_c:  {ch3.max_SA_for_c(rot_c):.12f} (expect 1.000000000000)")
    print(f"  k=3 rot_c + best_c1:", ch3.max_SA_for_c(rot_c, return_c1=True)[0])

    print("\n=== SWEEP Sym^k(C^2) FOR k = 3..14 AT p_ref = 0.22139222157712458!! ===")
    rng = np.random.default_rng(2026)
    for k in range(3, 15):
        ch = SymDepolChannel(k, eta_ref)
        best_d = 0.0; best_r = 0
        for r in range(k // 2 + 1):
            c = np.zeros(k + 1); c[r] = 1.0
            sv = ch.max_SA_for_c(c)
            if sv > best_d: best_d = sv; best_r = r
        best_s = best_d; best_c = np.zeros(k + 1); best_c[best_r] = 1.0
        # Also test parity-structured and general states!
        n_trials = 16 if k <= 8 else (8 if k <= 11 else 4)
        for trial in range(n_trials):
            if trial < 4:
                x0 = np.zeros(k + 1); x0[best_r] = 1.0; x0 += 0.15 * rng.standard_normal(k + 1)
            elif trial < 8:
                x0 = np.zeros(k + 1)
                for idx in range(best_r % 2, k + 1, 2):
                    x0[idx] = 1.0 if idx == best_r else 0.2 * rng.standard_normal()
            else:
                x0 = rng.standard_normal(k + 1)
            res = minimize(lambda x: -ch.max_SA_for_c(x), x0,
                           method='Nelder-Mead', options={'maxiter': 500 if k <= 8 else 250})
            if -res.fun > best_s:
                best_s = -res.fun; best_c = res.x / np.linalg.norm(res.x)
        mark = "  <=== SHATTERS GOEL q_3!!" if best_s > 1.0 + 1e-8 else ""
        print(f"  k={k:2d}: best |D_{best_r}^{k}> = {best_d:.10f} | best Sym^{k} = {best_s:.10f}{mark}", flush=True)
        if best_s > 0.999:
            print(f"         c = {np.round(best_c, 5)}", flush=True)
