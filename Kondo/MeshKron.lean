module

public import Kondo.MeshAxes
public import Kondo.MeshSchur

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {A B : Matrix I I ℝ} {H K : Matrix V V ℝ} {r : ℝ}

theorem along_bound (V : Type) [Fintype V] [DecidableEq V] (A : Matrix I I ℝ) :
    ‖along V A‖ ≤ ‖A‖ := by
  apply from_rows (norm_nonneg _)
  rintro ⟨i,x⟩
  simpa [Fintype.sum_prod_type,along,Matrix.one_apply,apply_ite abs] using row_le A i

theorem across_bound (I : Type) [Fintype I] [DecidableEq I] (H : Matrix V V ℝ) :
    ‖across I H‖ ≤ ‖H‖ := by
  apply from_rows (norm_nonneg _)
  rintro ⟨i,x⟩
  rw [Fintype.sum_prod_type,sum_comm]
  simpa [across,Matrix.one_apply,ite_mul,apply_ite abs] using row_le H x

theorem along_schur (V : Type) [Fintype V] [DecidableEq V] (A : Matrix I I ℝ) :
    schur (along V A) ≤ schur A := by
  apply schur_bound ((along_bound _ _).trans (to_schur A))
  rw [along_trans,← schur_sym A]
  exact (along_bound _ _).trans (to_schur _)

theorem across_schur (I : Type) [Fintype I] [DecidableEq I] (H : Matrix V V ℝ) :
    schur (across I H) ≤ schur H := by
  apply schur_bound ((across_bound _ _).trans (to_schur H))
  rw [across_trans,← schur_sym H]
  exact (across_bound _ _).trans (to_schur _)

end Mesh

end Kondo
