module

public import Kondo.ModeCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Readout

variable {V : Type} [Fintype V] {J K U : V → V → ℝ} {η f g v w e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ}

theorem balance {c y u : ℝ} (hc : 0 < c) (hy : 0 < y) (hu : 0 ≤ u) :
    ∃ a b : ℝ, a*b = u ∧ a^2 = u * Real.sqrt y / Real.sqrt c ∧
      b^2 = u * Real.sqrt c / Real.sqrt y := by
  let q := Real.sqrt y / Real.sqrt c
  have hq : 0 < q := by unfold q; positivity
  let a := Real.sqrt (u*q)
  have ha : a^2 = u*q := Real.sq_sqrt (by positivity)
  refine ⟨a,a/q,?_,by rw [ha]; unfold q; ring,?_⟩
  · rw [← mul_div_assoc,← sq,ha,mul_div_cancel_right₀ _ hq.ne']
  · rw [div_pow,ha,sq,mul_div_mul_right _ _ hq.ne']
    unfold q
    rw [div_div_eq_mul_div]

theorem strength {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∃ u : ℝ, 0 ≤ u ∧ u-u^2/2 = x ∧ u ≤ x+2*x^2 := by
  have he := Real.sq_sqrt (show 0 ≤ 1-2*x by linarith)
  have hn := Real.sqrt_nonneg (1-2*x)
  let u := 1-Real.sqrt (1-2*x)
  have hu : u-u^2/2 = x := by unfold u; linarith
  have hl : 0 ≤ u := by nlinarith [sq_nonneg u]
  have hr : u ≤ 1 := by unfold u; linarith
  have hm : u ≤ 2*x := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hr)]
  exact ⟨u,hl,hu,by nlinarith [pow_le_pow_left₀ hl hm 2]⟩

def price (c y x r : ℝ) := Real.sqrt y * Real.sqrt c * (x+((2:ℕ):ℝ)*x^2) *
  (1/((2:ℕ):ℝ) + r/(((8:ℕ):ℝ)*c))

theorem pay {c y x r : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (hr : 0 ≤ r)
    (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∃ a b : ℝ, y*(a*b-(a*b)^2/2) = y*x ∧ a^2/8*r + y*b^2/2 ≤ price c y x r := by
  rcases hy.eq_or_lt with h|h
  · subst y
    exact ⟨0,0,by simp,by simp [price]⟩
  obtain ⟨u,hu,he,hh⟩ := strength hx hx'
  obtain ⟨a,b,hab,ha,hb⟩ := balance hc h hu
  refine ⟨a,b,by rw [hab,he],?_⟩
  rw [ha,hb]
  simp only [price,Nat.cast_ofNat]
  apply le_trans (b := Real.sqrt y * Real.sqrt c * u * (1/2 + r/(8*c)))
  · apply le_of_eq
    have hc' := Real.sqrt_pos.mpr hc
    have hy' := Real.sqrt_pos.mpr h
    field_simp
    simp only [Real.sq_sqrt hc.le,Real.sq_sqrt h.le]
    ring
  · gcongr

end Readout

end Kondo
