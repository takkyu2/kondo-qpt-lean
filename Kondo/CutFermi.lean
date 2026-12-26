module

public import Kondo.SharpF

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

theorem fermi_reflect (T x : ℝ) : fermi T (-x) = 1 - fermi T x := by
  by_cases ht : T = 0
  · subst T
    rcases lt_trichotomy x 0 with hx|rfl|hx
    · simp [fermi,hx,hx.ne,not_lt.mpr hx.le]
    · norm_num [fermi]
    simp [fermi,hx,hx.ne',not_lt.mpr hx.le]
  rw [fermi,fermi,ite_eq_right ht,ite_eq_right ht,neg_div,Real.exp_neg]
  have he := Real.exp_pos (x/T)
  field_simp
  ring

theorem fermi_bounds {d x T : ℝ} (hd : 0 < d) (hx : 0 < x) (ht : 0 ≤ T)
    (htd : T ≤ d) :
    0 ≤ fermi T x ∧ fermi T x ≤ 2*d^2/(d^2+x^2) := by
  rcases ht.eq_or_lt with h|h
  · rw [← h,fermi,ite_eq_left rfl,ite_eq_right (not_lt.mpr hx.le),ite_eq_right hx.ne']
    exact ⟨le_rfl,by positivity⟩
  rw [fermi,ite_eq_right h.ne',← one_div]
  refine ⟨by positivity,?_⟩
  have hv := div_le_div_of_nonneg_left hx.le h htd
  have hb := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x/T)
  have hh : 1 + (x/d)^2 ≤ 2 * (1 + Real.exp (x/T)) := by
    linarith [pow_le_pow_left₀ (by positivity : 0 ≤ x/d) hv 2,
      show 0 ≤ x/T by positivity]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_pow] at hh
  have hs := mul_le_mul_of_nonneg_left hh (sq_nonneg d)
  rw [mul_add,mul_div_cancel₀ _ (by positivity : d^2 ≠ 0)] at hs
  linarith

theorem cut_error {d T : ℝ} (hd : 0 < d) (ht : 0 ≤ T) (htd : T ≤ d) (x : ℝ) :
    |fermi T x - cutF d x| ≤ 2*d^2/(d^2+x^2) := by
  have he (y : ℝ) (hy : 0 < y) : |fermi T y - cutF d y| ≤ 2*d^2/(d^2+y^2) := by
    rw [abs_le]
    obtain ⟨hf,hg⟩ := fermi_bounds hd hy ht htd
    obtain ⟨ha,hb⟩ := cutF_bounds hd hy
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
