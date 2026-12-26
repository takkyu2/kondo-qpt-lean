module

public import Kondo.Star

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-!
A coordination estimate obtained by resolving each hopping star into four legs.
It uses the charge cost and the triplet cost separately. The factor in the
singlet error is the sum of *squares* of the hoppings incident to the center.
-/

private theorem budget (g z u p q t x y : ℝ) (hg : 0 < g) (hz : 27*z ≤ g^2)
    (hz0 : 0 ≤ z) (hq : 0 ≤ q) (hp : 0 ≤ p) (ht : 0 ≤ t)
    (hx : x^2 ≤ z * p * q) (hy : y^2 ≤ 4*z * t * q) :
    g/3 * (q+t) + u/2*q - 9*z/(13*g)*p ≤
      g*t + (3*g/4+u/2)*q - (x+y) := by
  have hx' : x ≤ 13*g/36 * q + 9*z/(13*g)*p := by
    by_cases hq' : q = 0
    · subst q
      have hxn : x ≤ 0 := by nlinarith
      have h := mul_nonneg (div_nonneg (show 0 ≤ 9*z by positivity)
        (show 0 ≤ 13*g by positivity)) hp
      linarith
    have hpos := lt_of_le_of_ne hq (Ne.symm hq')
    apply le_of_mul_le_mul_left _ (show 0 < 13*g*q by positivity)
    field_simp
    nlinarith [sq_nonneg (18*x-13*g*q)]
  have hy' : y ≤ g/18*q + 2*g/3*t := by
    have ha : 0 ≤ g/18*q + 2*g/3*t := by positivity
    have hb : y^2 ≤ (g/18*q + 2*g/3*t)^2 := by
      nlinarith [sq_nonneg (g/18*q - 2*g/3*t), mul_le_mul_of_nonneg_right hz (mul_nonneg ht hq)]
    nlinarith
  linarith

variable {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    {ω : Op V →ₗ[ℝ] ℝ}

theorem onsite_bound (ho : Function.Injective o) (i : V) (hj : J i i = 0)
    (hr : rowSq J i ≤ z) (hg : 0 < g) (hz : 27*z ≤ g^2) (hω : State ω) :
    g/3 * (ω (Q i) + ω (T i)) + u/2*ω (Q i) - 9*z/(13*g)*ω (P i) ≤
      ω (atSite i (g • exchange + (u/2) • (charge * charge))) +
        3*g/4 - (1/2)*ω (starHop o J i) := by
  have hp := hω.cs (starHop o J i * P i) (Q i)
  rw [star_Pnorm o J ho hj, map_smul, smul_eq_mul, Q_trans, Q_sq] at hp
  have ht := hω.cs (starHop o J i * T i) (Q i)
  rw [Q_trans, Q_sq] at ht
  have hb := star_bound o J ho i hω (T i)
  rw [T_trans, T_sq] at hb
  have hzr : 0 ≤ rowSq J i := sum_nonneg fun _ _ => sq_nonneg _
  have hs := budget g z u _ _ _ _ _ hg hz (hzr.trans hr) (hω.q i) (hω.p i) (hω.t i)
    (hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (hω.p i)) (hω.q i)))
    (ht.trans (mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_right (by linarith) (hω.t i))) (hω.q i)))
  rw [onsite, star_split o J ho hj hω]
  simp only [map_add, map_smul, smul_eq_mul, hω.1]
  linarith

theorem energy_bound (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hs : ∀ i j, J i j = J j i) (hr : ∀ i, rowSq J i ≤ z)
    (hg : 0 < g) (hz : 27*z ≤ g^2) (hω : State ω) :
    g/3 * ((∑ i : V, ω (Q i)) + ∑ i : V, ω (T i)) +
      u/2*(∑ i : V, ω (Q i)) - 9*z/(13*g)*(∑ i : V, ω (P i)) ≤
      ω (H o J g u) + (Fintype.card V : ℝ)*(3*g/4) := by
  have hx := sum_le_sum (s := univ) fun i _ =>
    onsite_bound o J g u z ho i (hj i) (hr i) hg hz hω
  rw [H, kinetic_eq o J ho hj hs, map_add, map_smul, smul_eq_mul, map_sum, map_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_const,
    card_univ, nsmul_eq_mul] at hx
  linarith

end Kondo
