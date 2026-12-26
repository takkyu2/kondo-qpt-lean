module

public import Kondo.WaveBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

theorem low_nn (q d : ℝ) : 0 ≤ low q d := le_max_left _ _

theorem low_le (hq : 0 < q) (hd : 0 ≤ d) : low q d ≤ 1 := by
  have : 0 ≤ d/(2*q) := by positivity
  exact max_le zero_le_one (by linarith)

theorem low_cut (hq : 0 < q) (hd : 2*q/(1+2*q) ≤ d) : low q d = 0 := by
  rw [low,max_eq_left]
  rw [sub_nonpos,le_div_iff₀ (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hd
  linarith

theorem low_square (hq : 0 < q) (hq' : q ≤ 1/2) (hd : 0 ≤ d) {z : ℝ}
    (_hz : 0 ≤ z) (hz' : z ≤ 1) :
    low q d ≤ (1-z*d)^2 := by
  refine max_le (sq_nonneg _) ?_
  have hu := mul_le_mul_of_nonneg_left hz' hd
  have ht : d ≤ d/(2*q) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  nlinarith [sq_nonneg (z*d)]

theorem low_bump (hq : 0 < q) (hq' : q ≤ 1/2) (hd : 0 ≤ d) {z : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 1) {v : ℝ}
    (hv : 0 ≤ v) (ht : 1-v ≤ d/(2*q)-d) :
    low q d ≤ v*(1-z*d)^2 := by
  refine max_le (by positivity) ?_
  by_cases hu : v ≤ 1
  · have hh : 1-(1-z*d)^2 ≤ 2*d := by
      nlinarith [mul_le_mul_of_nonneg_left hz' hd,sq_nonneg (z*d)]
    nlinarith only [ht,mul_le_mul_of_nonneg_left hh hv,mul_le_mul_of_nonneg_left hu hd]
  exact (le_max_right _ _).trans ((low_square hq hq' hd hz hz').trans
    (le_mul_of_one_le_left (sq_nonneg _) (le_of_not_ge hu)))

end Infra

end Kondo
