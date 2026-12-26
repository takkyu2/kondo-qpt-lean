module

public import Kondo.RadialLow
public import Kondo.GullPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Neel

open Real DOS Reverse Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {C D A N L' P b y m r v a u d g δ ε : ℝ} {L : ℕ}

open Infra Radial

theorem bump {t y z : ℝ} (h : Laws t y) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    low (0.00225/1.3) (y/1.3) ≤ (1-z*(y/1.3))^2*t^54000+0.000135 := by
  have hh := pow_nonneg h.1 54000
  have hy := h.2.2.1
  have hy' : 0 ≤ y/1.3 := by positivity
  by_cases hd : 0.005 ≤ y
  · rw [low_cut (by norm_num) (by norm_num; linarith only [hd])]
    positivity
  have hv : √(1-t) ≤ 0.008 := le_of_not_ge (fun hu => hd (h.large hu))
  by_cases ht : 1/20000 ≤ √(1-t)
  · have hc := chord_bound h.1 h.2.1 (sqrt_nonneg _) (sq_sqrt (sub_nonneg.mpr h.2.1)).symm
    have hr := h.2.2.2.2.2.1 ht hv
    refine le_trans (low_bump (by norm_num : 0 < (0.00225:ℝ)/1.3)
      (by norm_num) hy' hz hz' hh ?_) ?_
    · norm_num
      linarith only [hc,hr,hy]
    rw [mul_comm]
    exact le_add_of_nonneg_right (by norm_num)
  have hs : (1-z*(y/1.3))^2 ≤ 1 := by
    have ha := mul_le_of_le_one_left hy' hz'
    nlinarith [mul_nonneg hz hy',show y/1.3 ≤ 1 by norm_num; linarith]
  have hm := mul_le_mul_of_nonneg_left (tiny h.1 h.2.1 (lt_of_not_ge ht)) (sq_nonneg (1-z*(y/1.3)))
  linarith only [low_square (by norm_num : 0 < (0.00225:ℝ)/1.3)
    (by norm_num) hy' hz hz',hs,hm]

end Neel

end Kondo
