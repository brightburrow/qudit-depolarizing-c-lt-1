import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from scipy.optimize import minimize

def apply_Dd_k(M, d, k, q):
    shape = [d] * (2 * k)
    out = M.reshape(shape)
    for j in range(k):
        perm = [j, k + j] + [i for i in range(2 * k) if i not in (j, k + j)]
        inv = np.argsort(perm)
        tmp = np.transpose(out, perm)
        tr = tmp[0, 0].copy()
        for a in range(1, d):
            tr = tr + tmp[a, a]
        fac = (q / d) * tr
        out = (1.0 - q) * out
        add = np.zeros_like(tmp)
        for a in range(d):
            add[a, a] = fac
        out = out + np.transpose(add, inv)
    return out.reshape(d**k, d**k)

def max_SA_and_grad(phi0, d, k, q, return_phi1=False, tol=1e-9):
    D = d**k
    phi0 = phi0 / np.linalg.norm(phi0)
    r0 = apply_Dd_k(np.outer(phi0, phi0.conj()), d, k, q)
    r0 = 0.5 * (r0 + r0.conj().T)
    ev, U = np.linalg.eigh(r0)
    ev = np.maximum(ev, 0.0)
    inv_d = 2.0 / np.maximum(ev[:, None] + ev[None, :], 1e-300)

    def mv(v):
        v = v - np.vdot(phi0, v) * phi0
        M = U.conj().T @ apply_Dd_k(np.outer(v, phi0.conj()), d, k, q) @ U
        Wh = U @ (inv_d * M) @ U.conj().T
        w = apply_Dd_k(Wh, d, k, q) @ phi0
        return w - np.vdot(phi0, w) * phi0

    op = LinearOperator((D, D), matvec=mv, dtype=complex)
    vals, vecs = eigsh(op, k=1, which='LA', tol=tol, maxiter=250)
    val = float(vals[0])
    phi1 = vecs[:, 0]
    phi1 = phi1 - np.vdot(phi0, phi1) * phi1
    phi1 = phi1 / np.linalg.norm(phi1)
    M = U.conj().T @ apply_Dd_k(np.outer(phi0, phi1.conj()), d, k, q) @ U
    W = U @ (inv_d * M) @ U.conj().T
    EW = apply_Dd_k(W, d, k, q)
    mu_conj = np.vdot(phi0, EW @ phi0)
    g = EW @ phi1 - 0.5 * apply_Dd_k(W @ W.conj().T + W.conj().T @ W, d, k, q) @ phi0 - mu_conj * phi1
    g = g - np.real(np.vdot(phi0, g)) * phi0
    if return_phi1:
        return val, 2.0 * g, phi1
    return val, 2.0 * g

def lbfgs_opt(psi_init, d, k, q, maxiter=80, real_only=False):
    D = d**k
    def pack(z):
        return np.real(z) if real_only else np.concatenate([np.real(z), np.imag(z)])
    def unpack(x):
        return x.astype(complex) if real_only else (x[:D] + 1j * x[D:])
    def fun(x):
        z = unpack(x)
        n = np.linalg.norm(z)
        if n < 1e-12:
            return 0.0, np.zeros_like(x)
        zn = z / n
        val, g = max_SA_and_grad(zn, d, k, q, tol=1e-8)
        # Chain rule through normalization zn = z / ||z||: grad_z = (g - Re<zn,g> zn)/||z||
        gz = (g - np.real(np.vdot(zn, g)) * zn) / n
        return -val, -pack(gz)
    x0 = pack(psi_init / np.linalg.norm(psi_init))
    res = minimize(fun, x0, jac=True, method='L-BFGS-B', options={'maxiter': maxiter, 'ftol': 1e-13, 'gtol': 1e-8})
    z = unpack(res.x); z /= np.linalg.norm(z)
    val, _, phi1 = max_SA_and_grad(z, d, k, q, return_phi1=True, tol=1e-11)
    return val, z, phi1

def find_q_crit(phi0, d, k, q_lo, q_hi):
    lo, hi = q_lo, q_hi
    for _ in range(45):
        mid = 0.5 * (lo + hi)
        val, _ = max_SA_and_grad(phi0, d, k, mid, tol=1e-11)
        if val > 1.0:
            lo = mid
        else:
            hi = mid
    return lo

if __name__ == "__main__":
    rng = np.random.default_rng(20261221)

    # ===== 1. QUBIT d=2, k=5 (FULL C^32!) at Goel's q_3 = 4*p_ref/3 =====
    p_ref = 0.22139222157712458
    q_ref = 4.0 * p_ref / 3.0
    print(f"=== QUBIT (d=2) k=5 FULL C^32 L-BFGS HUNT at p_ref={p_ref:.17f} ===", flush=True)
    d1 = np.zeros(8, dtype=complex); d1[1]=d1[2]=d1[4]=1/np.sqrt(3)
    d3 = np.zeros(8, dtype=complex); d3[7]=1.0
    rot_c = 0.998455 * d1 - 0.055568 * d3
    e00 = np.array([1,0,0,0], dtype=complex)
    phi_p = np.array([1,0,0,1], dtype=complex)/np.sqrt(2)
    psi_m = np.array([0,1,-1,0], dtype=complex)/np.sqrt(2)
    # Test 60 diverse starts!
    best5 = (0.0, None, None)
    starts = [
        ("rot_c x 00 + kick", np.kron(rot_c, e00) + 0.05 * rng.standard_normal(32)),
        ("rot_c x Phi+ + kick", np.kron(rot_c, phi_p) + 0.05 * rng.standard_normal(32)),
        ("rot_c x Psi- + kick", np.kron(rot_c, psi_m) + 0.05 * rng.standard_normal(32)),
        ("rot_c x 00 + cplx", np.kron(rot_c, e00) + 0.08 * (rng.standard_normal(32) + 1j*rng.standard_normal(32))),
        ("W3 x Phi+ + kick", np.kron(d1, phi_p) + 0.1 * rng.standard_normal(32)),
        ("W3 x Psi- + kick", np.kron(d1, psi_m) + 0.1 * rng.standard_normal(32)),
        ("rot_c x Psi- + big", np.kron(rot_c, psi_m) + 0.25 * rng.standard_normal(32)),
    ]
    # Add 25 random real and 15 random complex starts, plus sparse/entangled!
    for i in range(25):
        starts.append((f"rand_R_{i}", rng.standard_normal(32)))
    for i in range(15):
        starts.append((f"rand_C_{i}", rng.standard_normal(32) + 1j * rng.standard_normal(32)))
    for i in range(10):
        # random parity-odd states (odd Hamming weight!)
        v = np.zeros(32, dtype=complex)
        for idx in range(32):
            if idx.bit_count() % 2 == 1: v[idx] = rng.standard_normal()
        starts.append((f"odd_wt_{i}", v))

    hits = []
    for name, init in starts:
        real_only = (np.max(np.abs(np.imag(init))) < 1e-12)
        val, z, phi1 = lbfgs_opt(init, 2, 5, q_ref, maxiter=80, real_only=real_only)
        if val > best5[0]:
            best5 = (val, z, phi1)
        if val > 1.0 + 1e-9:
            print(f"  *** BOOM!! {name:20s}: S_A = {val:.12f} ***", flush=True)
            hits.append((val, name, z, phi1))
        elif val > 0.99999:
            print(f"  {name:20s}: S_A = {val:.12f}", flush=True)
    print(f"  BEST k=5 (57 starts): S_A = {best5[0]:.12f} (hits > 1+1e-9: {len(hits)})", flush=True)
    if hits:
        hits.sort(reverse=True, key=lambda x: x[0])
        _, nm, zb, p1b = hits[0]
        qc = find_q_crit(zb, 2, 5, q_ref, 0.33)
        print(f"  >>> NEW QUBIT RECORD!! {nm}: p_crit = {0.75*qc:.15f} (vs Goel q_3 = {p_ref:.15f}) <<<", flush=True)
        np.savez("/Users/marc/.gemini/antigravity/scratch/quantum-discovery/qubit_k5_record.npz",
                 phi0=zb, phi1=p1b, q_crit=qc, p_crit=0.75*qc)

    # ===== 2. QUTRIT d=3, k=3 (FULL C^27!) =====
    print(f"\n=== QUTRIT (d=3) k=3 FULL C^27 L-BFGS HUNT ===", flush=True)
    q3_init = 0.3339451
    def k3(a,b,c): v = np.zeros(27, dtype=complex); v[a*9+b*3+c]=1.0; return v
    w3 = (k3(1,0,0)+k3(0,1,0)+k3(0,0,1))/np.sqrt(3)
    starts3 = [
        ("W3", w3),
        ("W3 + kick", w3 + 0.1 * rng.standard_normal(27)),
        ("W3 + cplx", w3 + 0.1 * (rng.standard_normal(27) + 1j * rng.standard_normal(27))),
    ]
    for i in range(15):
        starts3.append((f"rand_R_{i}", rng.standard_normal(27)))
    best3 = (0.0, None, None)
    for name, init in starts3:
        real_only = (np.max(np.abs(np.imag(init))) < 1e-12)
        val, z, phi1 = lbfgs_opt(init, 3, 3, q3_init, maxiter=80, real_only=real_only)
        if val > best3[0]: best3 = (val, z, phi1)
        if val > 1.0 + 1e-7:
            print(f"  {name:16s}: S_A = {val:.10f}", flush=True)
    qc3 = find_q_crit(best3[1], 3, 3, 0.33, 0.37)
    print(f"  BEST QUTRIT k=3: q_crit = {qc3:.15f} (p = {8/9*qc3:.15f}, vs q1=1/3, c={3*(0.5-qc3):.6f})", flush=True)
    np.savez("/Users/marc/.gemini/antigravity/scratch/quantum-discovery/qutrit_k3_record.npz",
             phi0=best3[1], phi1=best3[2], q_crit=qc3)
