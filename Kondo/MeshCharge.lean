module

public import Kondo.MeshModal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {H : Matrix V V ℝ} {E : Levels H} {F G : V → Matrix I I ℝ}

theorem modal_row (E : Levels H) (F : V → Matrix I I ℝ) (i : I) (x y : V) :
    ∑ j, |modal E F (i,x) (j,y)| ≤ ∑ k, |E.U x k| * |E.U y k| * schur (F k) := by
  apply le_trans (sum_le_sum (fun j _ => Finset.abs_sum_le_sum_abs
    (fun k => E.U x k * E.U y k * F k i j) univ))
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  simp only [abs_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (schur_row (F k) i) (by positivity)

theorem mode_le (E : Levels H) (x k : V) : |E.U x k| ≤ 1 := by
  have h := orth_rows E x x
  rw [ite_eq_left rfl] at h
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs,sq,one_pow,← h]
  exact single_le_sum (fun y _ => mul_self_nonneg _) (mem_univ k)

end Mesh

end Kondo
