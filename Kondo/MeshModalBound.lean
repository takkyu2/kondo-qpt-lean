module

public import Kondo.MeshCharge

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

theorem modal_norm (E : Levels H) (F : V → Matrix I I ℝ) {b : V → ℝ}
    (h : ∀ k, schur (F k) ≤ b k) : ‖modal E F‖ ≤ (Fintype.card V:ℝ)*∑ k, b k := by
  have hp := fun k => (schur_pos _).trans (h k)
  apply from_rows (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun k _ => hp k)))
  rintro ⟨i,x⟩
  rw [Fintype.sum_prod_type,sum_comm]
  refine (sum_le_sum (g := fun _ => ∑ k, b k) fun y _ => ?_).trans_eq (by simp)
  apply le_trans (modal_row E F i x y)
  apply sum_le_sum
  intro k _
  exact (mul_le_of_le_one_left (schur_pos _) ((mul_le_of_le_one_left
    (abs_nonneg _) (mode_le E x k)).trans (mode_le E y k))).trans (h k)

theorem modal_schur (E : Levels H) (F : V → Matrix I I ℝ) {b : V → ℝ}
    (h : ∀ k, schur (F k) ≤ b k) : schur (modal E F) ≤ (Fintype.card V:ℝ)*∑ k, b k := by
  apply schur_bound (modal_norm E F h)
  rw [modal_trans]
  exact modal_norm E _ fun k => by rw [schur_sym];exact h k

end Mesh

end Kondo
