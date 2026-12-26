module

public import Kondo.HoneyLog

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

def ceilingQ (a b v : ℝ) := a + b*log v⁻¹

theorem ceil_at (a b : ℝ) (hs : 0 < s) :
    HasDerivAt (fun v => v*(ceilingQ a b v + b)) (ceilingQ a b s) s := by
  have hv : HasDerivAt (fun v : ℝ => log v⁻¹) (-(1/s)) s := by
    simp only [Real.log_inv,one_div]
    exact (Real.hasDerivAt_log hs.ne').neg
  convert (hasDerivAt_id' s).mul
    (((hv.const_mul b).const_add a).add_const b) using 1
  · rfl
  rw [ceilingQ]
  field_simp
  ring

theorem ceil_div_at (a b : ℝ) (hs : 0 < s) :
    HasDerivAt (fun v => -(a*log v⁻¹ + b/2*(log v⁻¹)^2)) (ceilingQ a b s / s) s := by
  have hv : HasDerivAt (fun v : ℝ => log v⁻¹) (-(1/s)) s := by
    simp only [Real.log_inv,one_div]
    exact (Real.hasDerivAt_log hs.ne').neg
  convert ((hv.const_mul a).add ((hv.pow 2).const_mul (b/2))).neg using 1
  rw [ceilingQ]
  field_simp
  ring

theorem ceil_cont (a b : ℝ) (hs : 0 < s) : ContinuousAt (ceilingQ a b) s := by
  unfold ceilingQ
  have h := hs.ne'
  have h' := inv_ne_zero h
  fun_prop

theorem ceil_int_plain (a b : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ v in Set.Ioc s 1, ceilingQ a b v) = a+b-s*(ceilingQ a b s+b) := by
  have he (v) (hv : v ∈ Set.uIcc s 1) : 0 < v :=
    by rw [Set.uIcc_of_le hs'] at hv; exact hs.trans_le hv.1
  have hi : IntervalIntegrable (ceilingQ a b) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    exact fun v hv => (ceil_cont a b (he v hv)).continuousWithinAt
  rw [← intervalIntegral.integral_of_le hs',intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => ceil_at a b (he v hv)) hi]
  simp [ceilingQ]

theorem ceil_int_div (a b : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
    (∫ v in Set.Ioc s 1, ceilingQ a b v / v) = a*log s⁻¹ + b/2*(log s⁻¹)^2 := by
  have he (v) (hv : v ∈ Set.uIcc s 1) : 0 < v :=
    by rw [Set.uIcc_of_le hs'] at hv; exact hs.trans_le hv.1
  have hi : IntervalIntegrable (fun v => ceilingQ a b v / v) volume s 1 := by
    apply ContinuousOn.intervalIntegrable
    exact fun v hv => ((ceil_cont a b (he v hv)).div continuousAt_id (he v hv).ne').continuousWithinAt
  rw [← intervalIntegral.integral_of_le hs',intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => ceil_div_at a b (he v hv)) hi]
  simp

end DOS

end Kondo
