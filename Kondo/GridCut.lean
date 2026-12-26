module

public import Kondo.GridPrice
public import Kondo.GridCompare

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

theorem transfer (hm : 10^64 ≤ m) :
    τ (fun k : Cube m => short (profile k)) ≤
      avg (fun k : Freq 16 => short (profile k)) := by
  have he (n : ℕ) (hn : n ≤ 80) := compare_zero (N:=16) (by omega : 8*n ≤ m)
  unfold τ avg at *
  simp only [short,sum_add_distrib,← Finset.sum_div,add_div]
  rw [sum_comm (s:=univ) (t:=range 80),sum_comm (s:=univ) (t:=range 80)]
  apply add_le_add
  · rw [Finset.sum_div,Finset.sum_div]
    exact sum_le_sum fun i hi => he i (mem_range.mp hi).le
  rw [div_right_comm,div_right_comm _ 2]
  exact div_le_div_of_nonneg_right (he 80 le_rfl) (by norm_num)

end Grid

end Kondo
