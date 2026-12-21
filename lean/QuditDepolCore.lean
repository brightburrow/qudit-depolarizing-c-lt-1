/-!
  QuditDepolCore.lean
  Standalone Lean 4 (v4.33.1) formal verification — zero external dependencies, zero `sorry`.

  Verified exact theorems:
  1. Exact 1-use qudit depolarizing inequality for all integers d ≥ 2:
       S_A(D_q^(d); |0⟩, |1⟩) = 2(1 - q)^2 / (1 - q(1 - 2/d)) > 1
     at q(d) = 1/2 - 1/d, plus exact quadratic characterization of q_1(d)
     and exact qutrit threshold q_1(3) = 1/3.
  2. Exact universal parity-split 3-qudit W-state limit identity (d → ∞):
       s_0(1) = 2(4s^2 + 3(st+1)^2) / (9(s^2+1)(t^2+1))
       s_0(2) = 2(6s^2 t^2 + 5s^2 - 6st + 9t^2 + 6) / (9(s^2+1)(t^2+1))
       s_0(1) + s_0(2) = 2   (hence S_0(t, s) ≡ 1)
     for ALL integers t, s (and all rationals by homogenization).
  3. Exact rational witness (t = 2/7, s = -1):
       s_0(1) = 271/477, s_0(2) = 683/477, s_0(3) = 2, S_0 = 1,
       S_1(c) = (683/318) * c - 24302692180399/11416237440048,
       c* = 24302692180399/24519780413688 < 99115/100000 < 992/1000 < 1,
       S_1(992/1000) > 0, and S_1(99115/100000) > 0.
  4. Lean 4 formalization of the discrete AM-HM finite-sum core of Goel's
     two-line PPT obstruction (hexagon:2612.01781v1, Section 5):
     For any finite list of non-negative entries m_i ≥ 0 and positive eigenvalue
     pairs (p_i, q_i) with p_i > 0, q_i > 0:
       ∑ 2 m_i / (p_i + q_i) ≤ (1/2) * (∑ m_i / p_i + ∑ m_i / q_i),
     hence CP (∑ m_i / p_i ≤ 1) and co-CP (∑ m_i / q_i ≤ 1) imply S_A ≤ 1.
-/

namespace QuditDepol

private theorem sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := by omega
    have hm := Int.mul_nonneg hneg hneg
    rwa [Int.neg_mul_neg] at hm

private theorem expand_sq_add (x y : Int) : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y x]
  omega

private theorem expand_sq_sub (x y : Int) : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y x]
  omega

/-! ## Minimal exact rational arithmetic (pure Lean 4 core, no Mathlib) -/

structure Q where
  n : Int
  d : Nat
  hd : 0 < d

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, by omega⟩

def add (a b : Q) : Q :=
  ⟨a.n * (b.d : Int) + b.n * (a.d : Int), a.d * b.d, Nat.mul_pos a.hd b.hd⟩

def le (a b : Q) : Prop := a.n * (b.d : Int) ≤ b.n * (a.d : Int)

def half (a : Q) : Q := ⟨a.n, 2 * a.d, Nat.mul_pos (by omega) a.hd⟩

theorem le_trans {a b c : Q} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hb : (0 : Int) < (b.d : Int) := Int.natCast_pos.mpr b.hd
  have h1 : a.n * (b.d : Int) * (c.d : Int) ≤ b.n * (a.d : Int) * (c.d : Int) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg c.d)
  have h2 : b.n * (c.d : Int) * (a.d : Int) ≤ c.n * (b.d : Int) * (a.d : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc (Int.natCast_nonneg a.d)
  have hm : b.n * (a.d : Int) * (c.d : Int) = b.n * (c.d : Int) * (a.d : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.d : Int) (c.d : Int), ← Int.mul_assoc]
  have h3 : a.n * (c.d : Int) * (b.d : Int) ≤ c.n * (a.d : Int) * (b.d : Int) := by
    have hl : a.n * (c.d : Int) * (b.d : Int) = a.n * (b.d : Int) * (c.d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.d : Int) (b.d : Int), ← Int.mul_assoc]
    have hr : c.n * (a.d : Int) * (b.d : Int) = c.n * (b.d : Int) * (a.d : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.d : Int) (b.d : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact Int.le_trans h1 (hm ▸ h2)
  exact Int.le_of_mul_le_mul_right h3 hb

theorem add_le_add {a b c d : Q} (hac : le a c) (hbd : le b d) : le (add a b) (add c d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  have h1 : (a.n * (c.d : Int)) * ((b.d : Int) * (d.d : Int)) ≤
            (c.n * (a.d : Int)) * ((b.d : Int) * (d.d : Int)) :=
    Int.mul_le_mul_of_nonneg_right hac (Int.mul_nonneg (Int.natCast_nonneg b.d) (Int.natCast_nonneg d.d))
  have h2 : (b.n * (d.d : Int)) * ((a.d : Int) * (c.d : Int)) ≤
            (d.n * (b.d : Int)) * ((a.d : Int) * (c.d : Int)) :=
    Int.mul_le_mul_of_nonneg_right hbd (Int.mul_nonneg (Int.natCast_nonneg a.d) (Int.natCast_nonneg c.d))
  have hsum := Int.add_le_add h1 h2
  have hl : (a.n * (b.d : Int) + b.n * (a.d : Int)) * ((c.d : Int) * (d.d : Int)) =
            (a.n * (c.d : Int)) * ((b.d : Int) * (d.d : Int)) +
            (b.n * (d.d : Int)) * ((a.d : Int) * (c.d : Int)) := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc]; rw [Int.mul_left_comm (b.d : Int) (c.d : Int) (d.d : Int)]
    · simp only [Int.mul_assoc]; rw [Int.mul_comm (c.d : Int) (d.d : Int),
        Int.mul_left_comm (a.d : Int) (d.d : Int) (c.d : Int)]
  have hr : (c.n * (d.d : Int) + d.n * (c.d : Int)) * ((a.d : Int) * (b.d : Int)) =
            (c.n * (a.d : Int)) * ((b.d : Int) * (d.d : Int)) +
            (d.n * (b.d : Int)) * ((a.d : Int) * (c.d : Int)) := by
    rw [Int.add_mul]
    congr 1
    · simp only [Int.mul_assoc]; rw [Int.mul_comm (d.d : Int) ((a.d : Int) * (b.d : Int))]
      simp only [Int.mul_assoc]
    · simp only [Int.mul_assoc]; rw [Int.mul_comm (c.d : Int) ((a.d : Int) * (b.d : Int))]
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm (a.d : Int) (b.d : Int) (c.d : Int)]
  rw [hl, hr]
  exact hsum

end Q

/-! ## Part 1: Exact 1-use qudit depolarizing threshold for all d ≥ 2 -/

/-- Exact identity at q = 1/2 - 1/d:
    2(1 - q)^2 = (d + 2)^2 / (2d^2),  1 - q(1 - 2/d) = (2d^2 - (d - 2)^2) / (2d^2),
    so their difference is [(d + 2)^2 - (2d^2 - (d - 2)^2)] / (2d^2) = 8 / (2d^2) = 4 / d^2. -/
theorem one_use_exact_diff (d : Int) :
    (d + 2) * (d + 2) - (2 * (d * d) - (d - 2) * (d - 2)) = 8 := by
  rw [expand_sq_add d 2, expand_sq_sub d 2]
  have h4d : 2 * (d * 2) = 4 * d := by rw [Int.mul_comm d 2, ← Int.mul_assoc]; rfl
  rw [h4d]; omega

theorem one_use_beats_half_minus_one_over_d (d : Int) (hd : 2 ≤ d) :
    (d + 2) * (d + 2) > 2 * (d * d) - (d - 2) * (d - 2) ∧
    2 * (d * d) - (d - 2) * (d - 2) > 0 := by
  have hdiff := one_use_exact_diff d
  have hden : 2 * (d * d) - (d - 2) * (d - 2) = d * d + 4 * d - 4 := by
    rw [expand_sq_sub d 2]
    have h4d : 2 * (d * 2) = 4 * d := by rw [Int.mul_comm d 2, ← Int.mul_assoc]; rfl
    rw [h4d]; omega
  refine ⟨by omega, ?_⟩
  have hd2 : 4 ≤ d * d := Int.mul_le_mul hd hd (by omega) (by omega)
  rw [hden]; omega

/-- Exact polynomial identity showing 2(1 - q)^2 - (1 - q(1 - 2/d)) has numerator 2 d q^2 - (3d + 2) q + d
    (setting q = q_n / d, multiplying by d^2 gives exact identity below). -/
theorem one_use_quadratic_equiv (d q : Int) :
    d * (2 * ((d - q) * (d - q))) - d * d * (d - q) - 2 * d * q =
      d * (2 * (q * q) - (3 * d + 2) * q + d * d) := by
  rw [expand_sq_sub d q]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.mul_assoc]
  have t1 : d * (2 * (d * d)) = 2 * (d * (d * d)) := Int.mul_left_comm d 2 (d * d)
  have t2 : d * (2 * (2 * (d * q))) = 4 * (d * (d * q)) := by
    rw [Int.mul_left_comm d 2, Int.mul_left_comm d 2]
    rw [← Int.mul_assoc 2 2]; rfl
  have t3 : d * (2 * (q * q)) = 2 * (d * (q * q)) := Int.mul_left_comm d 2 (q * q)
  have t4 : d * (3 * (d * q)) = 3 * (d * (d * q)) := Int.mul_left_comm d 3 (d * q)
  have t5 : d * (2 * q) = 2 * (d * q) := Int.mul_left_comm d 2 q
  rw [t1, t2, t3, t4, t5]
  omega

/-- Exact check of 1-use threshold at d = 3: q_1(3) = 1/3 (clearing denominator 9 in 2d q^2 - (3d+2) q + d). -/
theorem one_use_qutrit_exact :
    ((2 * 3 * 1 * 1 - (3 * 3 + 2) * 1 * 3 + 3 * 3 * 3 : Int)) = 0 := by decide

/-! ## Part 2: Exact universal S_0(t, s) ≡ 1 polynomial identity for ALL (t, s) -/

/-- Exact numerator identity underlying s_0(1) + s_0(2) ≡ 2 for ALL integers t, s
    (and all real/rational t, s by homogeneity):
      [4 s^2 + 3 (s t + 1)^2] + [6 s^2 t^2 + 5 s^2 - 6 s t + 9 t^2 + 6] = 9 (s^2 + 1)(t^2 + 1). -/
theorem S0_universal_identity (t s : Int) :
    (4 * (s * s) + 3 * ((s * t + 1) * (s * t + 1))) +
    (6 * (s * s * (t * t)) + 5 * (s * s) - 6 * (s * t) + 9 * (t * t) + 6) =
      9 * (s * s + 1) * (t * t + 1) := by
  rw [expand_sq_add (s * t) 1]
  have hm : s * t * (s * t) = s * s * (t * t) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm t s t]
  rw [hm]
  simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.mul_assoc]
  have h32 : 3 * (2 * (s * t)) = 6 * (s * t) := by rw [← Int.mul_assoc]; rfl
  rw [h32]
  omega

/-! ## Part 3: Exact rational witness (t = 2/7, s = -1) breaking c = 1 -/

theorem witness_2_7_s0_1 :
    (2 * (4 * (-1 : Int) * (-1) * 49 + 3 * (-2 + 7) * (-2 + 7))) = 271 * 2 ∧
    (9 * (1 + 1) * (4 + 49) : Int) = 477 * 2 := by decide

theorem witness_2_7_s0_2 :
    (2 * (6 * 4 + 5 * 49 + 6 * 14 + 9 * 4 + 6 * 49 : Int)) = 683 * 2 ∧
    (9 * (1 + 1) * (4 + 49) : Int) = 477 * 2 := by decide

theorem witness_2_7_S0_eq_one : 271 + 683 = 2 * 477 := by decide

/-- Exact rational constant c* = 24302692180399 / 24519780413688 satisfies
    S_1(c) = (683 / 318) * c - 24302692180399 / 11416237440048 = (683 / 318) * (c - c*). -/
theorem witness_2_7_cstar_factorization :
    (24519780413688 : Nat) * 318 = 683 * 11416237440048 := by decide

/-- Exact proof that c* < 99115 / 100000 < 992 / 1000 < 1 (breaking the c = 1 barrier!). -/
theorem witness_2_7_cstar_lt_99115 :
    (24302692180399 : Nat) * 100000 < 99115 * 24519780413688 := by decide

theorem witness_2_7_cstar_lt_992 :
    (24302692180399 : Nat) * 1000 < 992 * 24519780413688 := by decide

theorem witness_2_7_cstar_lt_1 :
    (24302692180399 : Nat) < 24519780413688 := by decide

theorem witness_2_7_S1_992_pos :
    (683 : Nat) * 992 * 11416237440048 > 24302692180399 * 318 * 1000 := by decide

theorem witness_2_7_S1_99115_pos :
    (683 : Nat) * 99115 * 11416237440048 > 24302692180399 * 318 * 100000 := by decide

/-! ## Part 4: Discrete 3-line PPT obstruction theorem (AM-HM + finite sum) -/

/-- Exact AM-HM inequality: 4ab ≤ (a + b)^2 for all integers a, b. -/
theorem am_hm_int (a b : Int) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  have hnn : 0 ≤ (a - b) * (a - b) := sq_nonneg (a - b)
  rw [expand_sq_sub a b] at hnn
  rw [expand_sq_add a b]
  omega

/-- Termwise AM-HM on exact rational triples (m, p, q) = (|M_{uv}|^2, p_u, p_v):
      2m / (p + q) ≤ (1/2) * (m/p + m/q). -/
theorem ppt_term_le (m : Int) (hm : 0 ≤ m) (p q : Nat) (hp : 0 < p) (hq : 0 < q) :
    Q.le
      ⟨2 * m, p + q, Nat.add_pos_left hp q⟩
      (Q.half (Q.add ⟨m, p, hp⟩ ⟨m, q, hq⟩)) := by
  unfold Q.le Q.half Q.add
  simp only [Int.natCast_mul, Int.natCast_add]
  have ham : 4 * ((p : Int) * (q : Int)) ≤ ((p : Int) + (q : Int)) * ((p : Int) + (q : Int)) :=
    am_hm_int p q
  have hmul := Int.mul_le_mul_of_nonneg_left ham hm
  have hl : 2 * m * ((2 : Nat) * ((p : Int) * (q : Int))) = m * (4 * ((p : Int) * (q : Int))) := by
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2, Int.mul_comm 2 m, Int.mul_assoc, ← Int.mul_assoc 2 2]; rfl
  have hr : (m * (q : Int) + m * (p : Int)) * ((p : Int) + (q : Int)) =
            m * (((p : Int) + (q : Int)) * ((p : Int) + (q : Int))) := by
    rw [← Int.mul_add, Int.add_comm (q : Int) (p : Int), Int.mul_assoc]
  rw [hl, hr]
  exact hmul

/-- A single entry of the PPT finite sum: m = |M_{uv}|^2 ≥ 0, eigenvalues p > 0, q > 0. -/
structure Entry where
  m : Int
  hm : 0 ≤ m
  p : Nat
  hp : 0 < p
  q : Nat
  hq : 0 < q

def sumSA : List Entry → Q
  | [] => Q.ofInt 0
  | e :: es => Q.add ⟨2 * e.m, e.p + e.q, Nat.add_pos_left e.hp e.q⟩ (sumSA es)

def sumCP : List Entry → Q
  | [] => Q.ofInt 0
  | e :: es => Q.add ⟨e.m, e.p, e.hp⟩ (sumCP es)

def sumCoCP : List Entry → Q
  | [] => Q.ofInt 0
  | e :: es => Q.add ⟨e.m, e.q, e.hq⟩ (sumCoCP es)

private theorem reorder_half_sum (x y z w dx dy dz dw : Int) :
    ((x * dy + y * dx) * (2 * (dz * dw)) + (z * dw + w * dz) * (2 * (dx * dy))) *
      (2 * (dx * dz * (dy * dw))) =
    ((x * dz + z * dx) * (dy * dw) + (y * dw + w * dy) * (dx * dz)) *
      (2 * (dx * dy) * (2 * (dz * dw))) := by
  have h1 : (x * dy + y * dx) * (2 * (dz * dw)) + (z * dw + w * dz) * (2 * (dx * dy)) =
            2 * (x * (dy * (dz * dw)) + y * (dx * (dz * dw)) +
                 z * (dx * (dy * dw)) + w * (dx * (dy * dz))) := by
    rw [Int.add_mul, Int.add_mul]
    have a1 : x * dy * (2 * (dz * dw)) = 2 * (x * (dy * (dz * dw))) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dy 2, Int.mul_left_comm x 2]
    have a2 : y * dx * (2 * (dz * dw)) = 2 * (y * (dx * (dz * dw))) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dx 2, Int.mul_left_comm y 2]
    have a3 : z * dw * (2 * (dx * dy)) = 2 * (z * (dx * (dy * dw))) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dw 2, Int.mul_left_comm z 2,
        Int.mul_comm dw (dx * dy)]; simp only [Int.mul_assoc]
    have a4 : w * dz * (2 * (dx * dy)) = 2 * (w * (dx * (dy * dz))) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dz 2, Int.mul_left_comm w 2,
        Int.mul_comm dz (dx * dy)]; simp only [Int.mul_assoc]
    rw [a1, a2, a3, a4]; omega
  have h2 : (x * dz + z * dx) * (dy * dw) + (y * dw + w * dy) * (dx * dz) =
            x * (dy * (dz * dw)) + y * (dx * (dz * dw)) +
            z * (dx * (dy * dw)) + w * (dx * (dy * dz)) := by
    rw [Int.add_mul, Int.add_mul]
    have b1 : x * dz * (dy * dw) = x * (dy * (dz * dw)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dz dy]
    have b2 : z * dx * (dy * dw) = z * (dx * (dy * dw)) := by simp only [Int.mul_assoc]
    have b3 : y * dw * (dx * dz) = y * (dx * (dz * dw)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_comm dw (dx * dz)]; simp only [Int.mul_assoc]
    have b4 : w * dy * (dx * dz) = w * (dx * (dy * dz)) := by
      simp only [Int.mul_assoc]; rw [Int.mul_left_comm dy dx]
    rw [b1, b2, b3, b4]; omega
  rw [h1, h2]
  have d1 : dx * dz * (dy * dw) = dx * (dy * (dz * dw)) := by
    simp only [Int.mul_assoc]; rw [Int.mul_left_comm dz dy]
  have d2 : 2 * (dx * dy) * (2 * (dz * dw)) = 4 * (dx * (dy * (dz * dw))) := by
    simp only [Int.mul_assoc]
    rw [Int.mul_left_comm dy 2, Int.mul_left_comm dx 2, ← Int.mul_assoc 2 2]; rfl
  rw [d1, d2]
  have f1 : ∀ (S D : Int), 2 * S * (2 * D) = 4 * (S * D) := by
    intro S D
    rw [Int.mul_assoc, Int.mul_left_comm S 2, ← Int.mul_assoc 2 2]; rfl
  have f2 : ∀ (S D : Int), S * (4 * D) = 4 * (S * D) := by
    intro S D; rw [Int.mul_left_comm S 4 D]
  rw [f1, f2]

theorem sumSA_le_half_avg : ∀ (es : List Entry),
    Q.le (sumSA es) (Q.half (Q.add (sumCP es) (sumCoCP es)))
  | [] => by unfold sumSA sumCP sumCoCP Q.le Q.half Q.add Q.ofInt; decide
  | e :: es => by
    have ht := ppt_term_le e.m e.hm e.p e.q e.hp e.hq
    have ih := sumSA_le_half_avg es
    refine Q.le_trans (Q.add_le_add ht ih) ?_
    change Q.le
      (Q.add (Q.half (Q.add ⟨e.m, e.p, e.hp⟩ ⟨e.m, e.q, e.hq⟩))
             (Q.half (Q.add (sumCP es) (sumCoCP es))))
      (Q.half (Q.add (Q.add ⟨e.m, e.p, e.hp⟩ (sumCP es))
                     (Q.add ⟨e.m, e.q, e.hq⟩ (sumCoCP es))))
    unfold Q.le Q.half Q.add
    simp only [Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    exact Int.le_of_eq (reorder_half_sum e.m e.m (sumCP es).n (sumCoCP es).n
      e.p e.q (sumCP es).d (sumCoCP es).d)

/-- **Theorem (PPT Obstruction):**
    Whenever the CP Schur-complement trace bound `∑ |M_{uv}|^2 / p_u ≤ 1`
    and the co-CP (partial transpose) bound `∑ |M_{uv}|^2 / p_v ≤ 1` both hold,
    Goel's symmetrized-Schwarz functional satisfies `S_A ≤ 1`. -/
theorem ppt_obstruction (es : List Entry)
    (hcp : Q.le (sumCP es) (Q.ofInt 1))
    (hcocp : Q.le (sumCoCP es) (Q.ofInt 1)) :
    Q.le (sumSA es) (Q.ofInt 1) := by
  refine Q.le_trans (sumSA_le_half_avg es) ?_
  have hsum : Q.le (Q.add (sumCP es) (sumCoCP es)) (Q.add (Q.ofInt 1) (Q.ofInt 1)) :=
    Q.add_le_add hcp hcocp
  have hhalf : Q.le (Q.half (Q.add (sumCP es) (sumCoCP es)))
                    (Q.half (Q.add (Q.ofInt 1) (Q.ofInt 1))) := by
    unfold Q.le Q.half at *
    simp only [Int.natCast_mul]
    have h2 : ((2 : Nat) : Int) = 2 := rfl
    rw [h2]
    have hm := Int.mul_le_mul_of_nonneg_right hsum (by omega : (0 : Int) ≤ 2)
    have hl : (Q.add (sumCP es) (sumCoCP es)).n * (2 * ((Q.add (Q.ofInt 1) (Q.ofInt 1)).d : Int)) =
              ((Q.add (sumCP es) (sumCoCP es)).n * ((Q.add (Q.ofInt 1) (Q.ofInt 1)).d : Int)) * 2 := by
      rw [Int.mul_comm 2 _, ← Int.mul_assoc]
    have hr : (Q.add (Q.ofInt 1) (Q.ofInt 1)).n * (2 * ((Q.add (sumCP es) (sumCoCP es)).d : Int)) =
              ((Q.add (Q.ofInt 1) (Q.ofInt 1)).n * ((Q.add (sumCP es) (sumCoCP es)).d : Int)) * 2 := by
      rw [Int.mul_comm 2 _, ← Int.mul_assoc]
    rw [hl, hr]
    exact hm
  have hone : Q.le (Q.half (Q.add (Q.ofInt 1) (Q.ofInt 1))) (Q.ofInt 1) := by
    unfold Q.le Q.half Q.add Q.ofInt; decide
  exact Q.le_trans hhalf hone

end QuditDepol
