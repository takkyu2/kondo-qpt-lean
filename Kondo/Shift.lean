module

public import Kondo.Spectrum

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

private theorem cross_le {t q x y r s : ℝ} (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hr : 0 < r) (hs : 0 ≤ s) (h : x^2 ≤ s*t*q) (hy : y = s/(4*r)) :
    x ≤ r*t + y*q := by
  subst y
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  have hh : s*t*q = 4*(r*t)*(s/(4*r)*q) := by field_simp
  rw [hh]
  nlinarith [sq_nonneg (r*t-s/(4*r)*q)]

theorem loss_nonneg {r z : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (h : 4*z < 3*r^2) :
    0 ≤ loss r z := div_nonneg (by positivity) (sub_nonneg.mpr h.le)

variable {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (r z : ℝ)
    {ω : Op V →ₗ[ℝ] ℝ}

theorem star_cross (ho : Function.Injective o) (i : V) (hj : J i i = 0)
    (hs : rowSq J i ≤ z) (hr : 0 < r) (hz : 4*z < 3*r^2) (h : State ω) :
    (1/2) * ω (starHop o J i) ≤
      r * ω (T i) + 3*r/4 * ω (Q i) + loss r z * ω (P i) := by
  have hp := h.cs (starHop o J i * P i) (Q i)
  rw [star_Pnorm o J ho hj, map_smul, smul_eq_mul, Q_trans, Q_sq] at hp
  have ht := h.cs (starHop o J i * T i) (Q i)
  rw [Q_trans, Q_sq] at ht
  have hb := star_bound o J ho i h (T i)
  rw [T_trans, T_sq] at hb
  have h0 : 0 ≤ z := (sum_nonneg fun _ _ => sq_nonneg _).trans hs
  have ha : 0 < 3*r/4 - z/r := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hr]
    nlinarith
  have h1 := cross_le (h.q i) (h.p i) ha h0
    (hp.trans (show rowSq J i * ω (P i) * ω (Q i) ≤ z * ω (Q i) * ω (P i) by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (h.q i)) (h.p i)))
    (show loss r z = z / (4 * (3*r/4-z/r)) by
      unfold loss
      have hy : 0 < 3*r^2-4*z := by linarith
      field_simp)
  have h2 := cross_le (h.t i) (h.q i) hr (show 0 ≤ 4*z by positivity)
    (ht.trans (mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (by linarith) (h.t i))) (h.q i)))
    (show z/r = 4*z/(4*r) by field_simp)
  rw [star_split o J ho hj h]
  linarith

theorem retention (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hs : ∀ i j, J i j = J j i) (hzr : ∀ i, rowSq J i ≤ z)
    (hr : 0 < r) (hz : 4*z < 3*r^2) (h : State ω) :
    ω (atomic V (g-r) u) - loss r z * (∑ i, ω (P i)) - Fintype.card V * (3*g/4) ≤
    ω (H o J g u) := by
  have hx := sum_le_sum (s := univ) fun i _ =>
    star_cross o J r z ho i (hj i) (hzr i) hr hz h
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hx
  rw [H_shift, kinetic_eq o J ho hj hs]
  simp only [atomic, map_add, map_sub, map_smul, smul_eq_mul, map_sum, h.1]
  linarith

theorem State.P_orth (h : State ω) (hv : ω (block 0) = 0) :
    (∑ i, ω (P i)) ≤ (Fintype.card V : ℝ) - 1 := by
  have he : 1 ≤ ω ((∑ i, T i) + ∑ i, Q i) := by
    apply h.block_bound
    intro I hh
    have hn : I ≠ 0 := fun hz => by subst I; linarith
    rw [add_mul, full_T, full_Q, ← add_smul, map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast count_pos hn) hh.le
  rw [map_add, map_sum, map_sum] at he
  linarith [h.totals]

theorem atomic_penalty (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u)
    (h : State ω) (hv : ω (block 0) = 0) :
    g ≤ ω (atomic V g u) + g/4 * ω (totalQ V * totalQ V) := by
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  apply h.block_bound
  intro I hi
  have hn : I ≠ 0 := fun he => by subst I; linarith
  rw [add_mul, atomic_block, smul_mul_assoc, map_add, map_smul, smul_eq_mul, map_smul,
    smul_eq_mul]
  have huq := mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (qCount I))
  by_cases he : qCount I = 1
  · rw [totalQ_single he, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hi.le
    unfold level
    linarith [mul_le_mul_of_nonneg_left (cost_pos hn) hg]
  have hpos := h.2.2 (totalQ V * block I)
  rw [transpose_mul, block_trans, totalQ_trans, ← totalQ_block,
    mul_assoc, ← mul_assoc (block I), ← totalQ_block, mul_assoc (totalQ V),
    block_sq, ← mul_assoc] at hpos
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hpos)
  apply mul_le_mul_of_nonneg_right _ hi.le
  unfold level
  linarith [mul_le_mul_of_nonneg_left (cost_neutral hn he) hg]

end Kondo
