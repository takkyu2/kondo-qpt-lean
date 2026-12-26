module

public import Kondo.Resid
public import Kondo.Equal
public import Kondo.Cut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

def poleReal (x s : ℝ) := ((poleDen s x)⁻¹).re

theorem pole_real (x s : ℝ) : poleReal x s = -x / (x^2 + s^2) := by
  simp [poleReal,poleDen,Complex.inv_re,Complex.normSq_apply,sq]

theorem pole_integrable (x : ℝ) {d : ℝ} (hd : 0 < d) :
    IntegrableOn (poleReal x) (Set.Ioi d) := by
  have hf : ContinuousOn (poleReal x) (Set.Ioi d) := by
    rw [show poleReal x = fun s => -x/(x^2+s^2) from funext (pole_real x)]
    exact continuousOn_const.div (by fun_prop) fun s hs => by
      have h : 0 < s := hd.trans hs
      positivity
  refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hd).const_mul
    |x|).mono' (hf.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h : 0 < s := hd.trans hs
  rw [pole_real,Real.rpow_neg h.le,Real.rpow_two,Real.norm_eq_abs,abs_div,abs_neg,
    abs_of_pos (by positivity : 0 < x^2+s^2),← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (le_add_of_nonneg_left (sq_nonneg _))

theorem pole_deriv (x : ℝ) {s : ℝ} (h : 0 < s) :
    HasDerivAt (fun y => Real.arctan (x/y)) (poleReal x s) s := by
  have hd := ((hasDerivAt_const s x).div (hasDerivAt_id' s) h.ne').arctan
  convert hd using 1
  simp only [pole_real,Pi.div_apply]
  field_simp
  ring

theorem pole_integral (x : ℝ) {d : ℝ} (hd : 0 < d) :
    (∫ s in Set.Ioi d, poleReal x s) = -Real.arctan (x/d) := by
  have ht : Tendsto (fun s : ℝ => x/s) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have ha : Tendsto (fun s : ℝ => Real.arctan (x/s)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.arctan_zero] using
      (Real.continuous_arctan.tendsto _).comp ht
  simpa only [zero_sub] using integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s hs => pole_deriv x (hd.trans_le hs)) (pole_integrable x hd) ha

/-- The same two positive-frequency tails as in freeK. -/
def cutF (d x : ℝ) : ℝ := 1/((2:ℕ):ℝ) +
  (((2:ℕ):ℝ)*(∫ s in Set.Ioi d, poleReal x s) - ∫ s in Set.Ioi (((2:ℕ):ℝ)*d), poleReal x s) / Real.pi

theorem cutF_eq {d : ℝ} (hd : 0 < d) (x : ℝ) :
    cutF d x = 1/2 + (-2*Real.arctan (x/d)+Real.arctan (x/(2*d)))/Real.pi := by
  rw [cutF,Nat.cast_ofNat,pole_integral _ hd,pole_integral _ (show 0 < 2*d by positivity)]
  ring

end Kondo
