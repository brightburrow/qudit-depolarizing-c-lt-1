"""Generate QuditDepolK4.lean: standalone pure Lean 4 (v4.33.1) direct Eq. (1) certificates
for the four k = 4 breakthroughs beating all k = 3 witnesses across d in {5, 6, 7, 8}:
  - d = 5: q = 23649/62500   = 0.378384 > q_3(5) = 0.378381620 (Phase I: real singlet-dressed)
  - d = 6: q = 196201/500000 = 0.392402 > q_3(6) = 0.392389556 (Phase I: real singlet-dressed)
  - d = 7: q = 40341/100000  = 0.403410 > q_3^full(7) = 0.403404285 > q_3^sym(7) (Phase I)
  - d = 8: q = 103079/250000 = 0.412316 > q_3(8) = 0.412310139 (Phase II: genuinely complex Z[i] GHZ_4)

Zero square roots, zero Mathlib, zero sorry, zero native_decide, zero set_option.
"""
from fractions import Fraction
from math import lcm
import numpy as np
from exact_k_hunt import apply_survive_tensor, partial_trace_outer, solve_sylvester_exact


def zi_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zi_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def zi_conj(x): return (x[0], -x[1])
def zi_sc(c, x): return (c * x[0], c * x[1])


def build_cert(dd, q_frac, u_int, v_int):
    qp, qq = q_frac.numerator, q_frac.denominator
    S_den = dd * qq
    aV = dd * (qq - qp) + qp
    bV = qp
    gV = dd * (qq - qp)
    assert aV - bV == gV and aV + (dd - 1) * bV == S_den

    ov_r = sum(ur * vr + ui * vi for (ur, ui), (vr, vi) in zip(u_int, v_int))
    ov_i = sum(ur * vi - ui * vr for (ur, ui), (vr, vi) in zip(u_int, v_int))
    assert ov_r == 0 and ov_i == 0
    v_norm2 = sum(vr * vr + vi * vi for vr, vi in v_int)
    is_real = all(ui == 0 for _, ui in u_int) and all(vi == 0 for _, vi in v_int)

    u_c = np.array([r + 1j * i for r, i in u_int], dtype=np.complex128)
    v_c = np.array([r + 1j * i for r, i in v_int], dtype=np.complex128)
    X_floats = []
    for mask in range(15):
        leak = [i for i in range(4) if (mask >> i) & 1]
        keep = [i for i in range(4) if not ((mask >> i) & 1)]
        m = len(keep)
        r_pt = partial_trace_outer(u_c, u_c, 4, keep, leak)
        m_pt = partial_trace_outer(u_c, v_c, 4, keep, leak)
        rho_f = apply_survive_tensor(r_pt, m, float(gV), float(bV))
        M_f = apply_survive_tensor(m_pt, m, float(gV), float(bV))
        _, X_f = solve_sylvester_exact(0.5 * (rho_f + rho_f.conj().T), M_f)
        X_floats.append(X_f)
    max_x = max(np.max(np.abs(Xf)) for Xf in X_floats)

    def build_block_int(mask):
        leak = [i for i in range(4) if (mask >> i) & 1]
        keep = [i for i in range(4) if not ((mask >> i) & 1)]
        m = len(keep); ell = len(leak); dim = 1 << m
        rpt = [[(0, 0) for _ in range(dim)] for _ in range(dim)]
        mpt = [[(0, 0) for _ in range(dim)] for _ in range(dim)]
        for oi in range(dim):
            for oj in range(dim):
                sr = (0, 0); sm = (0, 0)
                for lk in range(1 << ell):
                    bi = 0; bj = 0
                    for idx_k, pos in enumerate(keep):
                        if (oi >> (m - 1 - idx_k)) & 1: bi |= 1 << (3 - pos)
                        if (oj >> (m - 1 - idx_k)) & 1: bj |= 1 << (3 - pos)
                    for idx_l, pos in enumerate(leak):
                        if (lk >> (ell - 1 - idx_l)) & 1:
                            bi |= 1 << (3 - pos); bj |= 1 << (3 - pos)
                    sr = zi_add(sr, zi_mul(u_int[bi], zi_conj(u_int[bj])))
                    sm = zi_add(sm, zi_mul(u_int[bi], zi_conj(v_int[bj])))
                rpt[oi][oj] = sr; mpt[oi][oj] = sm
        def apply_Am(mat):
            cur = [row[:] for row in mat]
            for site in range(m):
                bit = 1 << (m - 1 - site)
                nxt = [[zi_sc(gV, cur[i][j]) for j in range(dim)] for i in range(dim)]
                for i in range(dim):
                    if i & bit: continue
                    for j in range(dim):
                        if j & bit: continue
                        tr = zi_add(cur[i][j], cur[i | bit][j | bit])
                        add_v = zi_sc(bV, tr)
                        nxt[i][j] = zi_add(nxt[i][j], add_v)
                        nxt[i | bit][j | bit] = zi_add(nxt[i | bit][j | bit], add_v)
                cur = nxt
            return cur
        return apply_Am(rpt), apply_Am(mpt)

    blocks = [build_block_int(mask) for mask in range(15)]

    for K in (2000, 10000, 50000, 200000):
        W_list = []; G_list = []; H_list = []
        G_r, G_i, H_r = 0, 0, 0
        for mask in range(15):
            ell = bin(mask).count("1"); dim = 1 << (4 - ell)
            wt = ((dd - 2) ** ell) * (bV ** ell)
            Xf = X_floats[mask]
            W = [[(int(round(Xf[r, c].real / max_x * K)),
                   0 if is_real else int(round(Xf[r, c].imag / max_x * K)))
                  for c in range(dim)] for r in range(dim)]
            W_list.append(W)
            R, M = blocks[mask]
            gr, gi = 0, 0
            for r in range(dim):
                for c in range(dim):
                    pr = zi_mul(zi_conj(M[r][c]), W[r][c])
                    gr += pr[0]; gi += pr[1]
            hr = 0
            for r in range(dim):
                for c in range(dim):
                    ar, ai = 0, 0
                    for k in range(dim):
                        p1 = zi_mul(W[c][k], zi_conj(W[r][k]))
                        p2 = zi_mul(zi_conj(W[k][c]), W[k][r])
                        ar += p1[0] + p2[0]; ai += p1[1] + p2[1]
                    hr += R[r][c][0] * ar - R[r][c][1] * ai
            G_list.append((gr, gi)); H_list.append(hr)
            G_r += wt * gr; G_i += wt * gi; H_r += wt * hr
        lhs = 2 * (G_r * G_r + G_i * G_i)
        rhs = (S_den ** 4) * v_norm2 * H_r
        if lhs > rhs and H_r > 0:
            margin = (lhs - rhs) / rhs
            print(f"  d={dd} q={q_frac}: K={K} CERTIFIED! margin={margin:+.3e}", flush=True)
            return {
                "d": dd, "qp": qp, "qq": qq, "aV": aV, "bV": bV, "gV": gV, "S_den": S_den,
                "u_int": u_int, "v_int": v_int, "v_norm2": v_norm2, "is_real": is_real,
                "W_list": W_list, "G_list": G_list, "H_list": H_list,
                "G_r": G_r, "G_i": G_i, "H_r": H_r, "margin": margin
            }
    raise RuntimeError(f"Failed d={dd}")


def make_phase1_ints(a_f, b_f, c2_f, s4_f):
    Lu = lcm(a_f.denominator, b_f.denominator)
    Lv = lcm(c2_f.denominator, s4_f.denominator)
    aI = a_f.numerator * (Lu // a_f.denominator)
    bI = b_f.numerator * (Lu // b_f.denominator)
    c2I = c2_f.numerator * (Lv // c2_f.denominator)
    s4I = s4_f.numerator * (Lv // s4_f.denominator)
    u = [(0, 0)] * 16; v = [(0, 0)] * 16
    for idx in range(16):
        w = bin(idx).count("1")
        if w == 1: u[idx] = (Lu, 0)
        elif w == 3: u[idx] = (bI, 0)
        elif w == 0: v[idx] = (Lv, 0)
        elif w == 2: v[idx] = (c2I, 0)
        elif w == 4: v[idx] = (s4I, 0)
    u[0b0011] = (aI, 0); u[0b1100] = (aI, 0)
    u[0b0101] = (-aI, 0); u[0b1010] = (-aI, 0)
    return u, v


def make_phase2_zi(r1_f, r2_f):
    L = lcm(r1_f.denominator, r2_f.denominator)
    r1I = r1_f.numerator * (L // r1_f.denominator)
    r2I = r2_f.numerator * (L // r2_f.denominator)
    u = [(0, 0)] * 16; v = [(0, 0)] * 16
    v[0b0000] = (1, 0); v[0b1111] = (1, 0)
    u[0b0000] = (L, 0); u[0b1111] = (-L, 0)
    u[0b1100] = (r1I, -r2I); u[0b0011] = (-r1I, r2I)
    u[0b0101] = (r1I, -r2I); u[0b1010] = (-r1I, r2I)
    u[0b1001] = (r1I, 2*r2I); u[0b0110] = (-r1I, -2*r2I)
    return u, v


specs_p1 = [
    (5, Fraction(23649, 62500),   Fraction(11, 24), Fraction(7, 39), Fraction(-29, 30), Fraction(-16, 41)),
    (6, Fraction(196201, 500000), Fraction(19, 41), Fraction(7, 36), Fraction(-33, 38), Fraction(-13, 34)),
    (7, Fraction(40341, 100000),  Fraction(7, 15),  Fraction(9, 44), Fraction(-38, 47), Fraction(-3, 8)),
]
certs = []
for dd, qf, a_f, b_f, c2_f, s4_f in specs_p1:
    u_i, v_i = make_phase1_ints(a_f, b_f, c2_f, s4_f)
    certs.append(build_cert(dd, qf, u_i, v_i))
u8_i, v8_i = make_phase2_zi(Fraction(24, 41), Fraction(1, 13))
certs.append(build_cert(8, Fraction(103079, 250000), u8_i, v8_i))

lines = ["""/-!
  QuditDepolK4.lean
  Standalone Lean 4 (v4.33.1) direct Eq. (1) violation certificates proving that
  4-use non-symmetric witnesses STRICTLY BEAT the optimal 3-use threshold q₃(d)
  across the crossover window d ∈ {5, 6, 7, 8}:
    - d = 5: q = 23649/62500   = 0.378384 > q₃(5) ≈ 0.37838162 (Phase I: real singlet-dressed)
    - d = 6: q = 196201/500000 = 0.392402 > q₃(6) ≈ 0.39238956 (Phase I: real singlet-dressed)
    - d = 7: q = 40341/100000  = 0.403410 > q₃^full(7) ≈ 0.40340429 > q₃^sym(7) ≈ 0.40340364
             (Phase I: ~98× wider margin over q₁(7) than symmetric 3-use!)
    - d = 8: q = 103079/250000 = 0.412316 > q₃(8) ≈ 0.41231014 (Phase II: genuinely complex ℤ[i] GHZ₄!)

  For every case, Lean 4 directly builds ALL 15 proper leakage sectors L ⊂ {0,1,2,3}
  from the single-qudit depolarizing map D_q^(d), checks exact orthogonality ⟨u|v⟩ = 0
  (so L = {0,1,2,3} has M = 0 identically), evaluates G_L = Tr(M_L† W_L) and
  H_L = Tr(ρ_L (W_L W_L† + W_L† W_L)) per mask in exact integer / Gaussian-integer ℤ[i]
  arithmetic, and proves:
      2 |G|² > S_den⁴ · ‖v‖² · H
  directly violating Goel's Eq. (1) at Z = W (zero square roots, zero Mathlib,
  zero `sorry`, zero `native_decide`, zero `set_option`!).
-/

namespace QuditDepolK4

structure ZI where
  r : Int
  i : Int
deriving BEq, DecidableEq

namespace ZI
def zero : ZI := ⟨0, 0⟩
def add (x y : ZI) : ZI := ⟨x.r + y.r, x.i + y.i⟩
def mul (x y : ZI) : ZI := ⟨x.r * y.r - x.i * y.i, x.r * y.i + x.i * y.r⟩
def conj (x : ZI) : ZI := ⟨x.r, -x.i⟩
def scale (c : Int) (x : ZI) : ZI := ⟨c * x.r, c * x.i⟩
end ZI

def popcount4 (mask : Nat) : Nat :=
  ((mask >>> 0) &&& 1) + ((mask >>> 1) &&& 1) + ((mask >>> 2) &&& 1) + ((mask >>> 3) &&& 1)

def keepSites (mask : Nat) : List Nat :=
  [0, 1, 2, 3].filter (fun p => ((mask >>> p) &&& 1) == 0)

def leakSites (mask : Nat) : List Nat :=
  [0, 1, 2, 3].filter (fun p => ((mask >>> p) &&& 1) == 1)

def rebuildIdx (keep leak : List Nat) (oIdx lIdx : Nat) : Nat :=
  let m := keep.length
  let ell := leak.length
  let b1 := (List.range m).foldl (fun acc ik =>
    let pos := keep.getD ik 0
    if ((oIdx >>> (m - 1 - ik)) &&& 1) == 1 then acc ||| (1 <<< (3 - pos)) else acc) 0
  (List.range ell).foldl (fun acc il =>
    let pos := leak.getD il 0
    if ((lIdx >>> (ell - 1 - il)) &&& 1) == 1 then acc ||| (1 <<< (3 - pos)) else acc) b1

def intPow (b : Int) : Nat → Int
  | 0 => 1
  | n + 1 => b * intPow b n

-- Real integer sector evaluator (Phase I: d = 5, 6, 7)
def getVR (v : List Int) (i : Nat) : Int := v.getD i 0
def getMR (M : List (List Int)) (i j : Nat) : Int := (M.getD i []).getD j 0

def dotR : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotR xs ys

def colR (M : List (List Int)) (j : Nat) : List Int := M.map (fun r => r.getD j 0)

def transposeR (M : List (List Int)) : List (List Int) :=
  (List.range M.length).map (fun j => colR M j)

def partialTraceR (u v : List Int) (mask : Nat) : List (List Int) :=
  let keep := keepSites mask
  let leak := leakSites mask
  let m := keep.length
  let ell := leak.length
  let dim := 1 <<< m
  let ldim := 1 <<< ell
  (List.range dim).map (fun oi =>
    (List.range dim).map (fun oj =>
      (List.range ldim).foldl (fun acc lk =>
        let bi := rebuildIdx keep leak oi lk
        let bj := rebuildIdx keep leak oj lk
        acc + getVR u bi * getVR v bj) 0))

def applySurvive1R (gV bV : Int) (m site : Nat) (cur : List (List Int)) : List (List Int) :=
  let dim := 1 <<< m
  let bit := 1 <<< (m - 1 - site)
  (List.range dim).map (fun i =>
    (List.range dim).map (fun j =>
      let base := gV * getMR cur i j
      if ((i &&& bit) == (j &&& bit)) then
        let i0 := i &&& (dim - 1 - bit)
        let j0 := j &&& (dim - 1 - bit)
        base + bV * (getMR cur i0 j0 + getMR cur (i0 ||| bit) (j0 ||| bit))
      else base))

def applySurviveMR (gV bV : Int) (m : Nat) (mat : List (List Int)) : List (List Int) :=
  (List.range m).foldl (fun cur site => applySurvive1R gV bV m site cur) mat

def symSqR (W : List (List Int)) : List (List Int) :=
  let WT := transposeR W
  W.map (fun wr => W.map (fun wc => dotR wr wc))
  |>.zipWith (List.zipWith (· + ·)) (WT.map (fun cr => WT.map (fun cc => dotR cr cc)))

def matInnerR (A B : List (List Int)) : Int :=
  (A.zipWith dotR B).foldl (· + ·) 0

def maskGH_R (gV bV : Int) (u v : List Int) (mask : Nat) (W : List (List Int)) : Int × Int :=
  let m := 4 - popcount4 mask
  let R := applySurviveMR gV bV m (partialTraceR u u mask)
  let M := applySurviveMR gV bV m (partialTraceR u v mask)
  (matInnerR M W, matInnerR R (symSqR W))

def innerProdR (u v : List Int) : Int := dotR u v
def normSqR (v : List Int) : Int := dotR v v

-- Gaussian-integer Z[i] sector evaluator (Phase II: d = 8)
def getVZ (v : List ZI) (i : Nat) : ZI := v.getD i ZI.zero
def getMZ (M : List (List ZI)) (i j : Nat) : ZI := (M.getD i []).getD j ZI.zero

def dotHerm : List ZI → List ZI → ZI
  | [], _ => ZI.zero
  | _, [] => ZI.zero
  | x :: xs, y :: ys => ZI.add (ZI.mul (ZI.conj x) y) (dotHerm xs ys)

def dotRealPart : List ZI → List ZI → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (x.r * y.r - x.i * y.i) + dotRealPart xs ys

def colZ (M : List (List ZI)) (j : Nat) : List ZI := M.map (fun r => r.getD j ZI.zero)
def transposeZ (M : List (List ZI)) : List (List ZI) := (List.range M.length).map (fun j => colZ M j)

def partialTraceZ (u v : List ZI) (mask : Nat) : List (List ZI) :=
  let keep := keepSites mask
  let leak := leakSites mask
  let m := keep.length
  let ell := leak.length
  let dim := 1 <<< m
  let ldim := 1 <<< ell
  (List.range dim).map (fun oi =>
    (List.range dim).map (fun oj =>
      (List.range ldim).foldl (fun acc lk =>
        let bi := rebuildIdx keep leak oi lk
        let bj := rebuildIdx keep leak oj lk
        ZI.add acc (ZI.mul (getVZ u bi) (ZI.conj (getVZ v bj)))) ZI.zero))

def applySurvive1Z (gV bV : Int) (m site : Nat) (cur : List (List ZI)) : List (List ZI) :=
  let dim := 1 <<< m
  let bit := 1 <<< (m - 1 - site)
  (List.range dim).map (fun i =>
    (List.range dim).map (fun j =>
      let base := ZI.scale gV (getMZ cur i j)
      if ((i &&& bit) == (j &&& bit)) then
        let i0 := i &&& (dim - 1 - bit)
        let j0 := j &&& (dim - 1 - bit)
        let tr := ZI.add (getMZ cur i0 j0) (getMZ cur (i0 ||| bit) (j0 ||| bit))
        ZI.add base (ZI.scale bV tr)
      else base))

def applySurviveMZ (gV bV : Int) (m : Nat) (mat : List (List ZI)) : List (List ZI) :=
  (List.range m).foldl (fun cur site => applySurvive1Z gV bV m site cur) mat

-- Entry (r, c) equals (W W† + W† W)[c, r] = dotHerm (row r of W) (row c of W) + dotHerm (col c of W) (col r of W),
-- so Tr(R (W W† + W† W)) = Re sum_{r,c} R[r,c] * (symSqTrZ W)[r,c].
def symSqTrZ (W : List (List ZI)) : List (List ZI) :=
  let WT := transposeZ W
  (W.map (fun wr => W.map (fun wc => dotHerm wr wc))).zipWith
    (List.zipWith ZI.add)
    (WT.map (fun cr => WT.map (fun cc => dotHerm cc cr)))

def matInnerHermZ (M W : List (List ZI)) : ZI :=
  (M.zipWith dotHerm W).foldl ZI.add ZI.zero

def matTraceRealZ (R AT : List (List ZI)) : Int :=
  (R.zipWith dotRealPart AT).foldl (· + ·) 0

def maskGH_Z (gV bV : Int) (u v : List ZI) (mask : Nat) (W : List (List ZI)) : ZI × Int :=
  let m := 4 - popcount4 mask
  let R := applySurviveMZ gV bV m (partialTraceZ u u mask)
  let M := applySurviveMZ gV bV m (partialTraceZ u v mask)
  (matInnerHermZ M W, matTraceRealZ R (symSqTrZ W))

def innerProdZ (u v : List ZI) : ZI := dotHerm u v
def normSqZ (v : List ZI) : Int := (dotHerm v v).r
"""]

for c in certs:
    dd = c["d"]
    if c["is_real"]:
        u_str = "[" + ", ".join(str(r) for r, _ in c["u_int"]) + "]"
        v_str = "[" + ", ".join(str(r) for r, _ in c["v_int"]) + "]"
        w_defs = []
        m_thms = []
        g_terms = []
        h_terms = []
        for mask in range(15):
            ell = bin(mask).count("1")
            W = c["W_list"][mask]
            ws = "[" + ", ".join("[" + ", ".join(str(r) for r, _ in row) + "]" for row in W) + "]"
            gm, hm = c["G_list"][mask][0], c["H_list"][mask]
            w_defs.append(f"def W{mask} : List (List Int) := {ws}")
            m_thms.append(f"theorem mask{mask}_ok : maskGH_R gV bV uVec vVec {mask} W{mask} = ({gm}, {hm}) := by decide")
            wt_expr = f"intPow (dV - 2) {ell} * intPow bV {ell}"
            g_terms.append(f"({wt_expr}) * ({gm})")
            h_terms.append(f"({wt_expr}) * ({hm})")
        lines.append(f"""
namespace D{dd}
def dV : Int := {dd}
def qP : Int := {c['qp']}
def qQ : Int := {c['qq']}
def aV : Int := {c['aV']}
def bV : Int := {c['bV']}
def gV : Int := {c['gV']}
def sDen : Int := {c['S_den']}
def uVec : List Int := {u_str}
def vVec : List Int := {v_str}
""" + "\n".join(w_defs) + f"""

theorem params_valid :
    0 < qP ∧ 2 * qP < qQ ∧ aV - bV = gV ∧ aV + (dV - 1) * bV = sDen ∧ sDen = dV * qQ := by decide
theorem orth_ok : innerProdR uVec vVec = 0 ∧ normSqR vVec = {c['v_norm2']} := by decide
""" + "\n".join(m_thms) + f"""
def totalG : Int := {" + ".join(g_terms)}
def totalH : Int := {" + ".join(h_terms)}
theorem eq1_violation :
    0 < totalH ∧ intPow sDen 4 * normSqR vVec * totalH < 2 * totalG * totalG := by decide
end D{dd}
""")
    else:
        u_str = "[" + ", ".join(f"⟨{r}, {i}⟩" for r, i in c["u_int"]) + "]"
        v_str = "[" + ", ".join(f"⟨{r}, {i}⟩" for r, i in c["v_int"]) + "]"
        w_defs = []
        m_thms = []
        gr_terms = []; gi_terms = []; h_terms = []
        for mask in range(15):
            ell = bin(mask).count("1")
            W = c["W_list"][mask]
            ws = "[" + ", ".join("[" + ", ".join(f"⟨{r}, {i}⟩" for r, i in row) + "]" for row in W) + "]"
            (gmr, gmi), hm = c["G_list"][mask], c["H_list"][mask]
            w_defs.append(f"def W{mask} : List (List ZI) := {ws}")
            m_thms.append(f"theorem mask{mask}_ok : maskGH_Z gV bV uVec vVec {mask} W{mask} = (⟨{gmr}, {gmi}⟩, {hm}) := by decide")
            wt_expr = f"intPow (dV - 2) {ell} * intPow bV {ell}"
            gr_terms.append(f"({wt_expr}) * ({gmr})")
            gi_terms.append(f"({wt_expr}) * ({gmi})")
            h_terms.append(f"({wt_expr}) * ({hm})")
        lines.append(f"""
namespace D{dd}
def dV : Int := {dd}
def qP : Int := {c['qp']}
def qQ : Int := {c['qq']}
def aV : Int := {c['aV']}
def bV : Int := {c['bV']}
def gV : Int := {c['gV']}
def sDen : Int := {c['S_den']}
def uVec : List ZI := {u_str}
def vVec : List ZI := {v_str}
""" + "\n".join(w_defs) + f"""

theorem params_valid :
    0 < qP ∧ 2 * qP < qQ ∧ aV - bV = gV ∧ aV + (dV - 1) * bV = sDen ∧ sDen = dV * qQ := by decide
theorem orth_ok : innerProdZ uVec vVec = ZI.zero ∧ normSqZ vVec = {c['v_norm2']} := by decide
""" + "\n".join(m_thms) + f"""
def totalGr : Int := {" + ".join(gr_terms)}
def totalGi : Int := {" + ".join(gi_terms)}
def totalH : Int := {" + ".join(h_terms)}
theorem eq1_violation :
    0 < totalH ∧ intPow sDen 4 * normSqZ vVec * totalH < 2 * (totalGr * totalGr + totalGi * totalGi) := by decide
end D{dd}
""")

lines.append("end QuditDepolK4\n")
out = "\n".join(lines)
with open("QuditDepolK4.lean", "w") as f:
    f.write(out)
print(f"Wrote QuditDepolK4.lean ({len(out)} bytes)!", flush=True)
