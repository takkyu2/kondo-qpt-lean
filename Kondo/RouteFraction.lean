module

public import Kondo.RouteLaw
public import Kondo.RouteCoverage
public import Kondo.RouteAdjacency

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open Kondo.Cubic CWalk

theorem fraction (h : Size m d) (i : Cube m) : 0.98792 * prob m i ≤ P m d i := by
  by_cases hi : i=0
  · rw [hi,prob_zero (by have := h.box; omega),P_zero,mul_zero]
  rw [P,removed,ite_eq_right hi,sub_zero,le_div_iff₀ (off_pos h)]
  have hp := (prob_ok m).2.1 i
  linarith only [covered h i,hp,mul_le_mul_of_nonneg_right h.off.2 hp]

theorem edge (h : Size m d) (i : Cube m) : 0.8068/6 * near m i ≤ P m d i := by
  by_cases hi : i=0
  · rw [hi,P_zero,near,cube_zero]
    norm_num
  rw [P,removed,ite_eq_right hi,sub_zero,le_div_iff₀ (off_pos h)]
  have hp : 0 ≤ near m i := sq_nonneg _
  linarith only [near_lower h i,hp,mul_le_mul_of_nonneg_right h.off.2 hp]

theorem compare_energy {u w : Cube m → ℝ} {a : ℝ} (h : ∀ i, a*w i ≤ u i)
    (k : Cube m) : a * energy w k ≤ energy u k := by
  rw [energy_form,energy_form,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (sub_nonneg.mpr (le_of_abs_le (co_abs k i)))

theorem gap (h : Size m d) (k : Cube m) : 0.8068/6 * Cubic.Q k ≤ 1-p d k := by
  have hh := compare_energy (edge h) k
  rw [energy,energy,show ∑ i, P m d i = 1 from (P_ok h).2.2] at hh
  exact hh

end Routes

end Kondo
