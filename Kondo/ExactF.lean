module

public import Kondo.WindowF

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

theorem cutF_sharp {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    cutF d x ≤ d^2/(2*(d^2+x^2)) := by
  have he := bias_nonneg (show 0 ≤ x/d by positivity)
  have hx' : (1+(x/d)^2)⁻¹ = d^2/(d^2+x^2) := by
    rw [div_pow,← one_div]
    field_simp
  rw [bias,hx'] at he
  rw [cutF_eq hd,show x/(2*d) = (x/d)/2 by ring]
  apply le_of_mul_le_mul_left _ Real.pi_pos
  rw [mul_add, mul_div_cancel₀ _ Real.pi_pos.ne']
  rw [show d^2 / (2 * (d^2+x^2)) = d^2 / (d^2+x^2) / 2 by field_simp]
  linarith

theorem fermi_sharp {d x T : ℝ} (hd : 0 < d) (hx : 0 < x) (ht : 0 ≤ T)
    (htd : T ≤ d/2) : fermi T x ≤ d^2/(2*(d^2+x^2)) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,fermi,ite_eq_left rfl,ite_eq_right (not_lt.mpr hx.le),ite_eq_right hx.ne']
    positivity
  have he := div_le_div_of_nonneg_left hx.le h htd
  rw [div_div_eq_mul_div,mul_comm x (2:ℝ),mul_div_assoc] at he
  have hb := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x/T)
  have hh : 2 * (1 + (x/d)^2) ≤ 1 + Real.exp (x/T) := by
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ 2*(x/d)) he 2,
      show 0 ≤ x/T by positivity]
  rw [fermi,ite_eq_right h.ne',← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_pow] at hh
  have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg d)
  rw [mul_left_comm,mul_add,mul_div_cancel₀ _ (by positivity : d^2 ≠ 0)] at hs
  linarith

theorem sharp_cut_error {d T : ℝ} (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d/2) (x : ℝ) :
    |fermi T x - cutF d x| ≤ d^2/(2*(d^2+x^2)) := by
  have he (y : ℝ) (hy : 0 < y) : |fermi T y - cutF d y| ≤ d^2/(2*(d^2+y^2)) := by
    rw [abs_le]
    have hf := (fermi_bounds hd hy ht (show T ≤ d by linarith)).1
    have hg := fermi_sharp hd hy ht htd
    have ha := (cutF_bounds hd hy).1
    have hb := cutF_sharp hd hy
    constructor <;> linarith
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · have hh := he (-x) (by linarith)
    rw [fermi_reflect,cutF_reflect hd,sub_sub_sub_cancel_left,abs_sub_comm,neg_sq] at hh
    exact hh
  · have hf := fermi_reflect T 0
    have hg := cutF_reflect hd 0
    rw [neg_zero] at hf hg
    rw [show fermi T 0 - cutF d 0 = 0 by linarith,abs_zero]
    positivity
  exact he _ hx

end Kondo
