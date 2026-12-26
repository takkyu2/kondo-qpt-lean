module

public import Kondo.BandPole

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

theorem damp_single (ht : 0 ≤ t) (hy : size y = 1) :
    size (damp e (hi 0 e y) t) ≤ 1 := by
  refine (contract _ _ ?_).trans_eq hy
  intro i
  rw [damp,hi]
  split
  · rename_i h
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg ht h.le)))
  simp

theorem damp_integral (hs : 0 < s) (hs' : s ≤ 1) (hy : size y = 1)
    (hp : 0 ≤ P) (hq : qRow s e y ≤ P^2) :
    (∫ v in (0:ℝ)..s⁻¹, size (damp e (hi 0 e y) v)) ≤ 1 + P*Real.log s⁻¹ := by
  have hi' := (damp_cont e (hi 0 e y)).intervalIntegrable (μ := volume)
  have hb : 1 ≤ s⁻¹ := one_le_inv₀ hs |>.mpr hs'
  have ha : IntervalIntegrable (fun v : ℝ => v⁻¹) volume 1 s⁻¹ := by
    rw [intervalIntegrable_inv_iff]
    exact Or.inr (by simp [Set.uIcc_of_le hb])
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi' 0 1) (hi' 1 s⁻¹)]
  apply add_le_add
  · have hh := intervalIntegral.integral_mono_on zero_le_one (hi' 0 1)
      (intervalIntegrable_const (c := (1:ℝ))) (fun _ hv => damp_single hv.1 hy)
    simpa using hh
  have he : ∀ v ∈ Set.Icc (1:ℝ) s⁻¹, size (damp e (hi 0 e y) v) ≤ P * v⁻¹ := by
    intro v hv
    have hv' := zero_lt_one.trans_le hv.1
    rw [← div_eq_mul_inv,le_div_iff₀ hv',mul_comm]
    exact damp_pole hs hp hq hv'.le (by rw [← le_div_iff₀ hs,one_div]; exact hv.2)
  refine (intervalIntegral.integral_mono_on hb (hi' 1 s⁻¹) (ha.const_mul P) he).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos zero_lt_one (by positivity),div_one]

def legLog (s P m : ℝ) := 2*s*P + m*(1+P*Real.log s⁻¹)

theorem cost_log (hs : 0 < s) (hs' : s ≤ 1) (hy : size y = 1)
    (hp : 0 ≤ P) (hq : qRow s e y ≤ P^2) (hm : 0 ≤ m) :
    Flow.cost s⁻¹ 0 m e y ≤ legLog s P m := by
  have h1 := low_projection hs hp hq
  have h2 := damp_pole hs hp hq (t := s⁻¹) (by positivity)
    (inv_mul_cancel₀ hs.ne').le
  rw [inv_mul_le_iff₀ hs] at h2
  have h3 := mul_le_mul_of_nonneg_left (damp_integral hs hs' hy hp hq) hm
  unfold Flow.cost legLog
  linarith only [h1,h2,h3]

theorem band_log (h : FreeModes J U e) (hj : ∀ i j, J i j = J j i)
    (hs : 0 < s) (hs' : s ≤ 1) (hp : 0 ≤ P) (hm : 0 ≤ m) (x : V)
    (hq : qSq J x s ≤ P^2) :
    bandLoss U e s⁻¹ 0 m x ≤ legLog s P m := by
  rw [← qRow_eq h hj hs] at hq
  have hy := bare_row h.2.1 x
  exact max_le (cost_log hs hs' hy hp hq hm)
    (cost_log hs hs' hy hp ((qRow_neg _ _ _).trans_le hq) hm)

end DOS

end Kondo
