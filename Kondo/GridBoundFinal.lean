module

public import Kondo.GridSum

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

theorem grid_short : avg (fun k : Freq 16 => short (profile k)) ≤ 1.22255 := by
  have h := sum_bound short money (10^6) money_bound
  rw [sumGrid1] at h
  rw [avg,size]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (by norm_num)

theorem grid2 : avg (fun k : Freq 16 => profile k^2) ≤ 0.11167 := by
  apply (power_bound _).trans
  rw [sumGrid2]
  norm_num [unit]

theorem grid3 : avg (fun k : Freq 16 => profile k^3) ≤ 0.00230 := by
  apply (power_bound _).trans
  rw [sumGrid3]
  norm_num [unit]

theorem grid4 : avg (fun k : Freq 16 => profile k^4) ≤ 0.03384 := by
  apply (power_bound _).trans
  rw [sumGrid4]
  norm_num [unit]

theorem grid5 : avg (fun k : Freq 16 => profile k^5) ≤ 0.00228 := by
  apply (power_bound _).trans
  rw [sumGrid5]
  norm_num [unit]

theorem green_bound (hm : 10^64 ≤ m) : green m ≤ 1.2465 :=
  crop hm grid_short grid4

theorem moment2 (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => profile k^2) ≤ 0.11167 :=
  (compare_zero (by omega : 8*2 ≤ m)).trans grid2

theorem moment3 (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => profile k^3) ≤ 0.00230 :=
  (compare_zero (by omega : 8*3 ≤ m)).trans grid3

theorem moment4 (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => profile k^4) ≤ 0.03384 :=
  (compare_zero (by omega : 8*4 ≤ m)).trans grid4

theorem moment5 (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => profile k^5) ≤ 0.00228 :=
  (compare_zero (by omega : 8*5 ≤ m)).trans grid5

end Grid

end Kondo
