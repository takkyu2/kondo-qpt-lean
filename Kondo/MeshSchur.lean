module

public import Kondo.MeshNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D A B : Matrix I I ℝ}
  {f u v : I → ℝ} {s t r : ℝ}

def schur (A : Matrix I I ℝ) := max ‖A‖ ‖Aᵀ‖

theorem schur_pos (A : Matrix I I ℝ) : 0 ≤ schur A :=
  (norm_nonneg _).trans (le_max_left _ _)

theorem to_schur (A : Matrix I I ℝ) : ‖A‖ ≤ schur A := le_max_left _ _

theorem schur_bound (ha : ‖A‖ ≤ r) (hb : ‖Aᵀ‖ ≤ r) : schur A ≤ r := max_le ha hb

@[simp] theorem schur_sym (A : Matrix I I ℝ) : schur Aᵀ = schur A := by
  rw [schur,schur,transpose_transpose,max_comm]

theorem schur_row (A : Matrix I I ℝ) (i : I) : ∑ j, |A i j| ≤ schur A :=
  (row_le A i).trans (to_schur A)

theorem schur_col (A : Matrix I I ℝ) (j : I) : ∑ i, |A i j| ≤ schur A := by
  rw [← schur_sym]
  exact schur_row Aᵀ j

theorem schur_mul (A B : Matrix I I ℝ) : schur (A*B) ≤ schur A * schur B := by
  apply schur_bound (product_norm (to_schur _) (to_schur _))
  rw [transpose_mul,mul_comm,← schur_sym B,← schur_sym A]
  exact product_norm (to_schur _) (to_schur _)

theorem schur_prod (ha : schur A ≤ s) (hb : schur B ≤ t) : schur (A*B) ≤ s*t :=
  (schur_mul _ _).trans (mul_le_mul ha hb (schur_pos _) ((schur_pos _).trans ha))

theorem schur_add (A B : Matrix I I ℝ) : schur (A+B) ≤ schur A + schur B := by
  apply schur_bound ((norm_add_le _ _).trans (add_le_add (to_schur _) (to_schur _)))
  rw [transpose_add,← schur_sym A,← schur_sym B]
  exact (norm_add_le _ _).trans (add_le_add (to_schur _) (to_schur _))

theorem schur_scale (a : ℝ) (A : Matrix I I ℝ) : schur (a • A) = |a| * schur A := by
  rw [schur,transpose_smul,scale_norm,scale_norm,schur,mul_max_of_nonneg _ _ (abs_nonneg _)]

theorem schur_one [Nonempty I] : schur (1 : Matrix I I ℝ) = 1 := by
  simp [schur]

end Mesh

end Kondo
