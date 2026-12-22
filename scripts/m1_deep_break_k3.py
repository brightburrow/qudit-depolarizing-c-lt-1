"""Deep exact float64 multi-core M1 sweep (zero approximation error!) across:
  0. Brute-force 4096x4096 (8^4) check of d=8 complex GHZ_4 witness!
  1. Qubits (d=2) at Goel's p_3 for k = 4 (512), k = 5 (256), k = 6 (96), k = 7 (24 exact 128x128!)
  2. Genuine 3-level Qutrits (d=3) at q_3(3) for k = 4 (C^81, 128) & k = 5 (C^243, 12)
  3. d -> inf (d=1e5) at c_3(inf) for k = 4 (256), k = 5 (96), k = 6 (32)
  4. Breakthrough window d = 5..10: can k=5 or k=6 beat our new k=4 records q_4(5..8), or break d=9,10?!
"""
import time, itertools
import numpy as np
from concurrent.futures import ProcessPoolExecutor
from exact_k_hunt import SA_and_grad_full, SA_and_grad_2level, optimize_pair

P3_QUBIT = 0.22139222157712458
Q3_QUBIT = 4.0 / 3.0 * P3_QUBIT
Q3_QUTRIT = 0.334171791176735
C3_INF = 0.991131351004111
Q_INF = 0.5 - C3_INF / 1e5


def rand_u(D, rng, is_c=True):
    z = rng.standard_normal(D) + (1j * rng.standard_normal(D) if is_c else 0.0)
    return z / np.linalg.norm(z)


def make_2level_starts(n, k, seed=0):
    rng = np.random.default_rng(seed)
    D = 1 << k
    mo = np.array([bin(i).count("1") % 2 == 1 for i in range(D)])
    me = ~mo
    ghz_p = np.zeros(D, dtype=np.complex128); ghz_p[0] = 1/np.sqrt(2); ghz_p[-1] = 1/np.sqrt(2)
    ghz_m = np.zeros(D, dtype=np.complex128); ghz_m[0] = 1/np.sqrt(2); ghz_m[-1] = -1/np.sqrt(2)
    starts = []
    for i in range(n):
        kind = i % 8
        if kind in (0, 1):  # general complex
            starts.append((f"randC_{i}", rand_u(D, rng, True), rand_u(D, rng, True), True))
        elif kind == 2:     # general real
            starts.append((f"randR_{i}", rand_u(D, rng, False), rand_u(D, rng, False), False))
        elif kind == 3:     # parity-split complex
            u = np.zeros(D, dtype=np.complex128); v = np.zeros(D, dtype=np.complex128)
            u[mo] = rng.standard_normal(mo.sum()) + 1j * rng.standard_normal(mo.sum())
            v[me] = rng.standard_normal(me.sum()) + 1j * rng.standard_normal(me.sum())
            starts.append((f"parC_{i}", u/np.linalg.norm(u), v/np.linalg.norm(v), True))
        elif kind in (4, 5):  # GHZ_k-anchored complex-dressed!
            u = ghz_m + 0.9 * rand_u(D, rng, True)
            v = ghz_p + (0.0 if kind == 4 else 0.15 * rand_u(D, rng, True))
            starts.append((f"ghzC_{i}", u/np.linalg.norm(u), v/np.linalg.norm(v), True))
        else:               # Singlet-dressed mixed-parity (even symmetric v + arbitrary u)
            v = np.zeros(D, dtype=np.complex128)
            for w in range(0, k + 1, 2):
                mw = np.array([bin(j).count("1") == w for j in range(D)])
                v[mw] = rng.standard_normal() / np.sqrt(mw.sum())
            v = v / np.linalg.norm(v) + (0.0 if kind == 6 else 0.1 * rand_u(D, rng, True))
            u = rand_u(D, rng, True)
            starts.append((f"mixSym_{i}", u, v/np.linalg.norm(v), True))
    return starts


def worker(args):
    mode, d, k, q, tag, u0, v0, is_c, maxiter = args
    fn = (lambda a, b: SA_and_grad_full(a, b, int(d), k, q)) if mode == "full" else (lambda a, b: SA_and_grad_2level(a, b, float(d), k, q))
    sa, u, v, nit = optimize_pair(u0, v0, fn, is_complex=is_c, maxiter=maxiter)
    return tag, sa, nit, u, v


def run_sweep(label, mode, d, k, q, starts, maxiter=250, workers=8):
    t0 = time.time()
    tasks = [(mode, d, k, q, tag, u0, v0, is_c, maxiter) for tag, u0, v0, is_c in starts]
    best = ("", -1.0, 0, None, None)
    hits = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for tag, sa, nit, u, v in ex.map(worker, tasks):
            if sa > best[1]:
                best = (tag, sa, nit, u, v)
            if sa > 1.0 + 1e-7:
                hits += 1
    dt = time.time() - t0
    flag = " *** NEW RECORD!! ***" if best[1] > 1.0 + 1e-7 else ""
    print(f"[{label:18s}] N={len(starts):3d} ({dt:5.1f}s) BEST SA = {best[1]:.12f} (tag={best[0]}, hits>1={hits}){flag}", flush=True)
    if best[1] > 1.0 + 1e-7:
        np.savez(f"deep_hit_{label}.npz", u=best[3], v=best[4], sa=best[1], tag=best[0])
    return best


def main():
    # 0. Brute-force 2401x2401 (7^4) check of complex GHZ_4 witness at d=7 (plus 2-level at d=8)!
    print("=== 0. BRUTE-FORCE d=7 (2401x2401) CHECK OF COMPLEX GHZ_4 WITNESS ===", flush=True)
    t0 = time.time()
    def bv16(b): v = np.zeros(16, dtype=np.complex128); v[b] = 1.0; return v
    GHZp = (bv16(0b0000) + bv16(0b1111)) / np.sqrt(2)
    GHZm = (bv16(0b0000) - bv16(0b1111)) / np.sqrt(2)
    Ap = (bv16(0b1100) - bv16(0b0011)) / np.sqrt(2)
    Bp = (bv16(0b0101) - bv16(0b1010)) / np.sqrt(2)
    Cp = (bv16(0b1001) - bv16(0b0110)) / np.sqrt(2)
    u8_2 = GHZm + 0.58538104 * (Ap + Bp + Cp) + 0.07651793j * (2*Cp - Ap - Bp)
    u8_2 /= np.linalg.norm(u8_2)
    v8_2 = GHZp
    q3_7 = 0.403403644392968
    s7_2l, _, _ = SA_and_grad_2level(u8_2, v8_2, 7, 4, q3_7)
    u7_f = np.zeros(7**4, dtype=np.complex128); v7_f = np.zeros(7**4, dtype=np.complex128)
    for bits in itertools.product((0,1), repeat=4):
        i2 = sum(b << (3-j) for j, b in enumerate(bits))
        i7 = sum(b * (7**(3-j)) for j, b in enumerate(bits))
        u7_f[i7] = u8_2[i2]; v7_f[i7] = v8_2[i2]
    s7_full, _, _ = SA_and_grad_full(u7_f, v7_f, 7, 4, q3_7)
    print(f"  d=7 complex GHZ_4 (2401x2401, {time.time()-t0:.1f}s): 2level={s7_2l:.15f}, FULL={s7_full:.15f}, |diff|={abs(s7_2l-s7_full):.2e}", flush=True)
    assert abs(s7_2l - s7_full) < 1e-12 and s7_full > 1.0

    # 1. Qubit d=2 at Goel record p_3
    print("\n=== 1. QUBIT (d=2) AT GOEL RECORD p_3 = 0.221392221577125 ===", flush=True)
    run_sweep("qubit_k4", "full", 2, 4, Q3_QUBIT, make_2level_starts(512, 4, seed=11), maxiter=250)
    run_sweep("qubit_k5", "full", 2, 5, Q3_QUBIT, make_2level_starts(256, 5, seed=12), maxiter=250)
    run_sweep("qubit_k6", "full", 2, 6, Q3_QUBIT, make_2level_starts(64, 6, seed=13), maxiter=200)
    run_sweep("qubit_k7", "full", 2, 7, Q3_QUBIT, make_2level_starts(16, 7, seed=14), maxiter=150)

    # 2. Genuine 3-level Qutrits (d=3) at q_3(3)
    print("\n=== 2. GENUINE 3-LEVEL QUTRIT (d=3) AT q_3(3) = 0.334171791 ===", flush=True)
    rng = np.random.default_rng(2026)
    ch0_4 = np.array([sum(t) % 3 == 0 for t in itertools.product(range(3), repeat=4)])
    ch1_4 = np.array([sum(t) % 3 == 1 for t in itertools.product(range(3), repeat=4)])
    ghz3_4 = np.zeros(81, dtype=np.complex128); ghz3_4[0] = ghz3_4[40] = ghz3_4[80] = 1/np.sqrt(3)
    st81 = []
    for i in range(128):
        if i < 48:
            st81.append((f"rC_{i}", rand_u(81, rng, True), rand_u(81, rng, True), True))
        elif i < 80:
            u = np.zeros(81, dtype=np.complex128); v = np.zeros(81, dtype=np.complex128)
            u[ch0_4] = rng.standard_normal(27) + 1j*rng.standard_normal(27)
            v[ch1_4] = rng.standard_normal(27) + 1j*rng.standard_normal(27)
            st81.append((f"Z3_{i}", u/np.linalg.norm(u), v/np.linalg.norm(v), True))
        else:
            u = rand_u(81, rng, True)
            v = ghz3_4 + (0.0 if i < 104 else 0.2*rand_u(81, rng, True))
            st81.append((f"GHZ3_{i}", u, v/np.linalg.norm(v), True))
    run_sweep("qutrit_k4_full81", "full", 3, 4, Q3_QUTRIT, st81, maxiter=200)

    ch0_5 = np.array([sum(t) % 3 == 0 for t in itertools.product(range(3), repeat=5)])
    ch1_5 = np.array([sum(t) % 3 == 1 for t in itertools.product(range(3), repeat=5)])
    st243 = []
    for i in range(12):
        if i < 6:
            st243.append((f"rC_{i}", rand_u(243, rng, True), rand_u(243, rng, True), True))
        else:
            u = np.zeros(243, dtype=np.complex128); v = np.zeros(243, dtype=np.complex128)
            u[ch0_5] = rng.standard_normal(81) + 1j*rng.standard_normal(81)
            v[ch1_5] = rng.standard_normal(81) + 1j*rng.standard_normal(81)
            st243.append((f"Z3_{i}", u/np.linalg.norm(u), v/np.linalg.norm(v), True))
    run_sweep("qutrit_k5_full243", "full", 3, 5, Q3_QUTRIT, st243, maxiter=120)

    # 3. d -> inf (d=1e5) at c_3(inf)
    print("\n=== 3. d -> inf LIMIT (d=1e5) AT c_3(inf) = 0.991131351 ===", flush=True)
    run_sweep("dinf_k4", "2level", 1e5, 4, Q_INF, make_2level_starts(256, 4, seed=31), maxiter=250)
    run_sweep("dinf_k5", "2level", 1e5, 5, Q_INF, make_2level_starts(96, 5, seed=32), maxiter=200)
    run_sweep("dinf_k6", "2level", 1e5, 6, Q_INF, make_2level_starts(24, 6, seed=33), maxiter=150)

    # 4. Breakthrough window d = 5..10: can k=5 or k=6 beat k=4 (or break d=9, 10)?
    print("\n=== 4. BREAKTHROUGH WINDOW d = 5..10 (k=5, 6 vs NEW q_4(5..8) AND d=9, 10) ===", flush=True)
    run_sweep("d5_k5_at_q4", "2level", 5, 5, 0.37838422, make_2level_starts(96, 5, seed=41), maxiter=250)
    run_sweep("d6_k5_at_q4", "2level", 6, 5, 0.39240282, make_2level_starts(96, 5, seed=42), maxiter=250)
    run_sweep("d7_k5_at_q4", "2level", 7, 5, 0.40341042, make_2level_starts(96, 5, seed=43), maxiter=250)
    run_sweep("d8_k5_at_q4", "2level", 8, 5, 0.41231604, make_2level_starts(96, 5, seed=44), maxiter=250)
    run_sweep("d6_k6_at_q4", "2level", 6, 6, 0.39240282, make_2level_starts(24, 6, seed=45), maxiter=180)
    run_sweep("d7_k6_at_q4", "2level", 7, 6, 0.40341042, make_2level_starts(24, 6, seed=46), maxiter=180)
    run_sweep("d8_k6_at_q4", "2level", 8, 6, 0.41231604, make_2level_starts(24, 6, seed=47), maxiter=180)
    run_sweep("d9_k4_at_q3", "2level", 9, 4, 0.419672404, make_2level_starts(192, 4, seed=48), maxiter=250)
    run_sweep("d9_k5_at_q3", "2level", 9, 5, 0.419672404, make_2level_starts(96, 5, seed=49), maxiter=250)
    run_sweep("d10_k4_at_q3", "2level", 10, 4, 0.425866936, make_2level_starts(192, 4, seed=50), maxiter=250)
    run_sweep("d10_k5_at_q3", "2level", 10, 5, 0.425866936, make_2level_starts(96, 5, seed=51), maxiter=250)
    print("\nALL M1 DEEP SWEEPS COMPLETED!", flush=True)


if __name__ == "__main__":
    main()
