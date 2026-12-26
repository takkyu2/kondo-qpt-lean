module

public import Kondo.GridCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

def green (m : ℕ) := τ (fun k : Cube m => (1-profile k)⁻¹)

theorem crop (hm : 10^64 ≤ m)
    (h1 : avg (fun k : Freq 16 => short (profile k)) ≤ 1.22255)
    (h2 : avg (fun k : Freq 16 => profile k^4) ≤ 0.03384) :
    green m ≤ 1.2465 := by
  have hv := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun k _ => price (m:=m) k)
    (volume m).le
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,← sum_div,add_div,add_div,
    mul_div_assoc,div_right_comm _ 2.35] at hv
  have hb := (compare_zero (by omega : 8*4 ≤ m)).trans h2
  have hs := (transfer hm).trans h1
  have hr := rest_90 hm
  unfold rest at hr
  change τ (fun k : Cube m => γ k^180*(1-γ k)⁻¹) ≤ 0.05143 at hr
  refine hv.trans ((add_le_add (add_le_add hs (mul_le_mul_of_nonneg_left hb
    (by norm_num : (0:ℝ) ≤ 0.058))) (div_le_div_of_nonneg_right hr
      (by norm_num : (0:ℝ) ≤ 2.35))).trans ?_)
  norm_num

end Grid

end Kondo
