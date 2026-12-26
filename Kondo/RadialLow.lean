module

public import Kondo.RadialLaws
public import Kondo.RadialChord

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Infra Diffusion Trinomial
variable {z t y : ℝ} {L : ℕ} {d : ℝ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

theorem tiny (ht : 0 ≤ t) (hu : t ≤ 1) (hx : √(1-t) < 1/20000) :
    1-t^54000 ≤ 0.000135 := by
  have hh := one_add_mul_le_pow (a := t-1) (by linarith) 54000
  rw [show 1+(t-1)=t by ring,show ((54000:ℕ):ℝ)=54000 by norm_num] at hh
  nlinarith only [hh,sq_sqrt (sub_nonneg.mpr hu),hx,sqrt_nonneg (1-t)]

theorem Laws.bump (h : Laws t y) (hz : 0 ≤ z) (hz' : z ≤ 1) :
    low 0.00225 y ≤ (1-z*y)^2*t^54000+0.000135 := by
  have hh := pow_nonneg h.1 54000
  have hy := h.2.2.1
  by_cases hd : 0.005 ≤ y
  · rw [low_cut (by norm_num) (by linarith only [hd])]
    positivity
  have hv : √(1-t) ≤ 0.008 := le_of_not_ge (fun hu => hd (h.large hu))
  by_cases ht : 1/20000 ≤ √(1-t)
  · have hc := chord_bound h.1 h.2.1 (sqrt_nonneg _) (sq_sqrt (sub_nonneg.mpr h.2.1)).symm
    have hr := h.2.2.2.2.2.1 ht hv
    refine le_trans (low_bump (by norm_num) (by norm_num) hy hz hz' hh ?_) ?_
    · rw [le_sub_iff_add_le,le_div_iff₀ (by norm_num)]
      linarith only [hc,hr,hy]
    rw [mul_comm]
    exact le_add_of_nonneg_right (by norm_num)
  have hs : (1-z*y)^2 ≤ 1 := by
    have ha := mul_le_of_le_one_left hy hz'
    nlinarith [mul_nonneg hz hy]
  have hm := mul_le_mul_of_nonneg_left (tiny h.1 h.2.1 (lt_of_not_ge ht)) (sq_nonneg (1-z*y))
  linarith only [low_square (by norm_num : 0 < (0.00225:ℝ)) (by norm_num) hy hz hz',hs,hm]

theorem low_bound (h : Size L d) (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (i : Honey L) :
    let K := freeK (honeyJ L) d
    low 0.00225 (e i/Infra.count K) ≤ (1-e i/value K)^2*τ i^54000+0.000135 := by
  obtain ⟨hr,_,_,hD,_,hd,_⟩ := parameters h
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) hd
  have hb := (laws h he i).bump (div_nonneg hp.le hr.pos.le)
    ((div_le_one hr.pos).mpr (by linarith only [hD]))
  rw [mul_comm _ (e i/_),div_mul_div_cancel₀ hp.ne'] at hb
  exact hb

end Radial

end Kondo
