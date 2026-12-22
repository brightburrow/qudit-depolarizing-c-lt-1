"""Exact float64 envelope-theorem optimizer for Goel's quadratic criterion S_A = 2R
on multi-use depolarizing channels (full d^k x d^k AND 2-level sector-decomposed all-d).

Zero power-iteration approximation, zero degenerate-eigenvalue backward NaNs.
"""
import itertools
import numpy as np
from scipy.optimize import minimize

# ---------------------------------------------------------------------------
# Fast exact tensor application of single-site depolarizing map:
#   D_q^(d)(rho) = (1 - q) rho + (q / d) Tr(rho) I_d
# and 2-level surviving branch:
#   A(sigma) = (1 - q) sigma + (q / d) Tr(sigma) I_2
# ---------------------------------------------------------------------------

def apply_depol_tensor(X, d, k, q):
    r"""Apply D_q^(d)^{\otimes k} to a (d^k, d^k) matrix X in O(k d^{2k})."""
    g = 1.0 - q
    b = q / d
    Y = X.reshape((d,) * (2 * k))
    for site in range(k):
        tr = np.trace(Y, axis1=site, axis2=k + site)
        Y = g * Y
        sl = [slice(None)] * (2 * k)
        for val in range(d):
            sl[site] = val
            sl[k + site] = val
            Y[tuple(sl)] += b * tr
    return Y.reshape((d**k, d**k))


def apply_survive_tensor(X, m, g, b):
    r"""Apply A^{\otimes m} where A(s) = g s + b Tr(s) I_2 to (2^m, 2^m) matrix X."""
    if m == 0:
        return X.copy()
    Y = X.reshape((2,) * (2 * m))
    for site in range(m):
        tr = Y.take(0, axis=site).take(0, axis=m + site - 1) + Y.take(1, axis=site).take(1, axis=m + site - 1)
        Y = g * Y
        sl0 = [slice(None)] * (2 * m); sl0[site] = 0; sl0[m + site] = 0
        sl1 = [slice(None)] * (2 * m); sl1[site] = 1; sl1[m + site] = 1
        Y[tuple(sl0)] += b * tr
        Y[tuple(sl1)] += b * tr
    return Y.reshape((2**m, 2**m))


def solve_sylvester_exact(rho, M):
    """Given Hermitian PSD rho and matrix M, solve rho X + X rho = 2 M via exact float64 eigh.
    Returns (SA, X)."""
    evals, evecs = np.linalg.eigh(rho)
    evals = np.maximum(evals, 0.0)
    Mb = evecs.conj().T @ M @ evecs
    den = evals[:, None] + evals[None, :]
    mask = den > 1e-300
    Xb = np.zeros_like(Mb)
    Xb[mask] = (2.0 * Mb[mask]) / den[mask]
    SA = float(np.real(np.vdot(Mb, Xb)))
    X = evecs @ Xb @ evecs.conj().T
    return SA, X


# ---------------------------------------------------------------------------
# Engine 1: Full d^k x d^k exact S_A and envelope-theorem gradient w.r.t. (u, v)
# ---------------------------------------------------------------------------

def SA_and_grad_full(u_hat, v_hat, d, k, q):
    """Compute exact (SA, g_u, g_v) where delta SA = Re<du|g_u> + Re<dv|g_v>."""
    rho0 = apply_depol_tensor(np.outer(u_hat, u_hat.conj()), d, k, q)
    rho0 = 0.5 * (rho0 + rho0.conj().T)
    M = apply_depol_tensor(np.outer(u_hat, v_hat.conj()), d, k, q)
    SA, X = solve_sylvester_exact(rho0, M)
    PhiX = apply_depol_tensor(X, d, k, q)
    XX = X @ X.conj().T + X.conj().T @ X
    PhiXX = apply_depol_tensor(XX, d, k, q)
    g_u = 2.0 * (PhiX @ v_hat) - (PhiXX @ u_hat)
    g_v = 2.0 * (PhiX.conj().T @ u_hat)
    return SA, g_u, g_v


# ---------------------------------------------------------------------------
# Engine 2: Exact 2-level sector-decomposed S_A and gradient for arbitrary d
# ---------------------------------------------------------------------------

def partial_trace_outer(u, v, k, keep, leak):
    """Compute Tr_leak(|u><v|) as a (2^m, 2^m) matrix where m = len(keep)."""
    m = len(keep)
    ut = u.reshape((2,) * k).transpose(keep + leak).reshape(1 << m, -1)
    vt = v.reshape((2,) * k).transpose(keep + leak).reshape(1 << m, -1)
    return ut @ vt.conj().T


def apply_op_on_keep(G, vec, k, keep, leak):
    r"""Apply (G_keep \otimes I_leak) to vector vec in C^{2^k}."""
    m = len(keep)
    perm = keep + leak
    inv = np.argsort(perm)
    vt = vec.reshape((2,) * k).transpose(perm).reshape(1 << m, -1)
    out = (G @ vt).reshape((2,) * k).transpose(inv).reshape(-1)
    return out


def SA_and_grad_2level(u_hat, v_hat, d, k, q):
    r"""Exact 2-level embedded (C^2)^{\otimes k} \subset (C^d)^{\otimes k} for any d >= 2."""
    dtype = np.result_type(u_hat, v_hat, np.float64)
    u_hat = np.asarray(u_hat, dtype=dtype)
    v_hat = np.asarray(v_hat, dtype=dtype)
    g = 1.0 - q
    b = q / d
    SA_tot = 0.0
    g_u = np.zeros_like(u_hat)
    g_v = np.zeros_like(v_hat)
    for mask in range((1 << k) - 1):
        leak = [i for i in range(k) if (mask >> i) & 1]
        keep = [i for i in range(k) if not ((mask >> i) & 1)]
        ell = len(leak)
        m = k - ell
        weight = ((d - 2) * b) ** ell
        if weight == 0.0:
            continue
        r_pt = partial_trace_outer(u_hat, u_hat, k, keep, leak)
        m_pt = partial_trace_outer(u_hat, v_hat, k, keep, leak)
        rho_L = apply_survive_tensor(r_pt, m, g, b)
        rho_L = 0.5 * (rho_L + rho_L.conj().T)
        M_L = apply_survive_tensor(m_pt, m, g, b)
        sa_L, X_L = solve_sylvester_exact(rho_L, M_L)
        SA_tot += weight * sa_L
        PhiX = apply_survive_tensor(X_L, m, g, b)
        XX = X_L @ X_L.conj().T + X_L.conj().T @ X_L
        PhiXX = apply_survive_tensor(XX, m, g, b)
        g_u += weight * (2.0 * apply_op_on_keep(PhiX, v_hat, k, keep, leak)
                         - apply_op_on_keep(PhiXX, u_hat, k, keep, leak))
        g_v += weight * (2.0 * apply_op_on_keep(PhiX.conj().T, u_hat, k, keep, leak))
    return SA_tot, g_u, g_v


# ---------------------------------------------------------------------------
# Gram-Schmidt parameterization + exact reverse-mode chain rule for L-BFGS-B
# ---------------------------------------------------------------------------

def unpack_and_eval(x, D, is_complex, eval_fn):
    """Map unconstrained real vector x -> orthonormal (u_hat, v_hat), compute (-SA, -grad_x)."""
    if is_complex:
        u = x[:D] + 1j * x[D:2*D]
        v = x[2*D:3*D] + 1j * x[3*D:4*D]
    else:
        u = x[:D].astype(np.float64)
        v = x[D:2*D].astype(np.float64)

    nu = np.linalg.norm(u)
    u_hat = u / nu
    ov = np.vdot(u_hat, v)
    w = v - ov * u_hat
    nw = np.linalg.norm(w)
    v_hat = w / nw

    SA, g_uh, g_vh = eval_fn(u_hat, v_hat)

    g_w = (g_vh - np.real(np.vdot(v_hat, g_vh)) * v_hat) / nw
    g_v = g_w - np.vdot(u_hat, g_w) * u_hat
    g_uh_tot = g_uh - np.conj(ov) * g_w - np.vdot(g_w, u_hat) * v
    g_u = (g_uh_tot - np.real(np.vdot(u_hat, g_uh_tot)) * u_hat) / nu

    if is_complex:
        grad = np.concatenate([g_u.real, g_u.imag, g_v.real, g_v.imag])
    else:
        grad = np.concatenate([g_u.real, g_v.real])
    return -SA, -grad


def optimize_pair(u0, v0, eval_fn, is_complex=True, maxiter=400, ftol=1e-15, gtol=1e-11):
    D = len(u0)
    if is_complex:
        x0 = np.concatenate([u0.real, u0.imag, v0.real, v0.imag]).astype(np.float64)
    else:
        x0 = np.concatenate([u0.real, v0.real]).astype(np.float64)
    res = minimize(
        lambda x: unpack_and_eval(x, D, is_complex, eval_fn),
        x0, method="L-BFGS-B", jac=True,
        options={"maxiter": maxiter, "ftol": ftol, "gtol": gtol}
    )
    x = res.x
    if is_complex:
        u = x[:D] + 1j * x[D:2*D]; v = x[2*D:3*D] + 1j * x[3*D:4*D]
    else:
        u = x[:D]; v = x[D:2*D]
    u = u / np.linalg.norm(u)
    v = v - np.vdot(u, v) * u
    v = v / np.linalg.norm(v)
    SA, _, _ = eval_fn(u, v)
    return SA, u, v, res.nit


def self_test():
    rng = np.random.default_rng(42)
    print("=== 1. FINITE-DIFFERENCE GRADIENT & CROSS-ENGINE SELF-TEST ===")
    d, k, q = 3, 2, 0.34
    D = d**k
    x = rng.standard_normal(4 * D)
    f0, g0 = unpack_and_eval(x, D, True, lambda u, v: SA_and_grad_full(u, v, d, k, q))
    eps = 1e-6
    g_fd = np.zeros_like(g0)
    for i in range(len(x)):
        xp = x.copy(); xp[i] += eps
        xm = x.copy(); xm[i] -= eps
        fp, _ = unpack_and_eval(xp, D, True, lambda u, v: SA_and_grad_full(u, v, d, k, q))
        fm, _ = unpack_and_eval(xm, D, True, lambda u, v: SA_and_grad_full(u, v, d, k, q))
        g_fd[i] = (fp - fm) / (2 * eps)
    err1 = np.max(np.abs(g0 - g_fd))
    print(f"  Full engine (d=3,k=2,complex): SA={-f0:.12f}, max|grad - FD| = {err1:.3e}")
    assert err1 < 1e-8

    d, k, q = 3, 3, 0.3341717
    D2 = 1 << k
    x2 = rng.standard_normal(4 * D2)
    f2, g2 = unpack_and_eval(x2, D2, True, lambda u, v: SA_and_grad_2level(u, v, d, k, q))
    g2_fd = np.zeros_like(g2)
    for i in range(len(x2)):
        xp = x2.copy(); xp[i] += eps
        xm = x2.copy(); xm[i] -= eps
        fp, _ = unpack_and_eval(xp, D2, True, lambda u, v: SA_and_grad_2level(u, v, d, k, q))
        fm, _ = unpack_and_eval(xm, D2, True, lambda u, v: SA_and_grad_2level(u, v, d, k, q))
        g2_fd[i] = (fp - fm) / (2 * eps)
    err2 = np.max(np.abs(g2 - g2_fd))
    u2 = x2[:D2] + 1j * x2[D2:2*D2]; v2 = x2[2*D2:3*D2] + 1j * x2[3*D2:4*D2]
    u2 /= np.linalg.norm(u2); v2 -= np.vdot(u2, v2) * u2; v2 /= np.linalg.norm(v2)
    uf = np.zeros(d**k, dtype=np.complex128); vf = np.zeros(d**k, dtype=np.complex128)
    for bits in itertools.product((0, 1), repeat=k):
        idx2 = sum(b << (k - 1 - i) for i, b in enumerate(bits))
        idxf = sum(b * (d ** (k - 1 - i)) for i, b in enumerate(bits))
        uf[idxf] = u2[idx2]; vf[idxf] = v2[idx2]
    sa_full, _, _ = SA_and_grad_full(uf, vf, d, k, q)
    print(f"  2-level engine (d=3,k=3,complex): SA={-f2:.15f}, full={sa_full:.15f}, |diff|={abs(-f2 - sa_full):.2e}, max|grad-FD|={err2:.3e}")
    assert abs(-f2 - sa_full) < 1e-13 and err2 < 1e-8

    p_ref = 0.22139222157712458
    q_ref = 4.0 / 3.0 * p_ref
    gens = ["XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"]
    P = np.eye(32, dtype=np.complex128)
    paulis = {"I": np.eye(2), "X": np.array([[0,1],[1,0]]), "Z": np.array([[1,0],[0,-1]])}
    for gs in gens:
        G = np.array([[1.0]], dtype=np.complex128)
        for ch in gs: G = np.kron(G, paulis[ch])
        P = P @ (0.5 * (np.eye(32) + G))
    u5 = P[:, 0]; u5 /= np.linalg.norm(u5)
    X5 = np.array([[1.0]], dtype=np.complex128)
    for _ in range(5): X5 = np.kron(X5, paulis["X"])
    v5 = X5 @ u5; v5 /= np.linalg.norm(v5)
    sa5, gu5, gv5 = SA_and_grad_full(u5, v5, 2, 5, q_ref)
    assert np.isfinite(sa5) and np.all(np.isfinite(gu5)) and np.all(np.isfinite(gv5))
    print(f"  Degenerate [[5,1,3]]_2 check: SA={sa5:.12f}, ||g_u||={np.linalg.norm(gu5):.3e} (NO NaNs!)")
    print("ALL SELF-TESTS PASSED!\n")


if __name__ == "__main__":
    self_test()
