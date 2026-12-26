module

public import Kondo.PairBand

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Kondo.Flow Resp

variable {U : Matrix V V ℝ} {e y : V → ℝ} {m t : ℝ}

open Real

variable {a b d : ℝ} {x : V}

variable {η : V → ℝ}

def timeSq (r v : ℝ) := v * (exp (-(v*r)))^2

theorem timeSq_deriv (r v : ℝ) :
    HasDerivAt (fun t => -(1+2*r*t)/4 * exp (-(t*r)*2))
      (r^2 * timeSq r v) v := by
  have hv := (hasDerivAt_id' v)
  have hh := (((hv.const_mul (2*r)).const_add 1).neg.div_const 4).mul
    (((hv.mul_const r).neg.mul_const 2).exp)
  convert hh using 1
  simp only [Pi.neg_apply]
  rw [timeSq,sq (exp _),← Real.exp_add,← mul_two (-(v*r))]
  ring

theorem timeSq_energy (hr : 0 ≤ r) (hb : 0 ≤ b) :
    r^2 * (∫ v in (0:ℝ)..b, timeSq r v) ≤ 1/4 := by
  have hi : Continuous (fun v => r^2 * timeSq r v) := by unfold timeSq; fun_prop
  rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => timeSq_deriv r v) (hi.intervalIntegrable _ _)]
  simp only [mul_zero,zero_mul,neg_zero,add_zero,exp_zero,mul_one]
  have hh : 0 ≤ (1+2*r*b)*exp (-(b*r)*2) := by positivity
  linarith only [hh]

theorem timeSq_time (hr : 0 ≤ r) (hb : 0 ≤ b) :
    (∫ v in (0:ℝ)..b, timeSq r v) ≤ b^2/2 := by
  have hi : Continuous (timeSq r) := by unfold timeSq; fun_prop
  refine le_trans (intervalIntegral.integral_mono_on hb (hi.intervalIntegrable _ _)
    (continuous_id'.intervalIntegrable _ _) ?_) ?_
  · intro v hv
    exact mul_le_of_le_one_right hv.1 (pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hv.1 hr))))
  rw [integral_id]
  norm_num

theorem timeSq_cost (hs : 0 < s) (hr : 0 ≤ r) (hb : 0 ≤ b) (hbs : b*s ≤ 1/2) :
    (∫ v in (0:ℝ)..b, timeSq r v) ≤ 3/8 * (s^2+r^2)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (timeSq_time hr hb) (sq_nonneg s)
  have hv := pow_le_pow_left₀ (mul_nonneg hb hs.le) hbs 2
  linarith only [hh,hv,timeSq_energy hr hb]

end DOS

end Kondo
