module

public import Kondo.MeshControl
public import Kondo.MeshCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem schur_sub {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℝ) :
    schur (A-B) ≤ schur A + schur B := by
  rw [sub_eq_add_neg]
  exact (schur_add _ _).trans_eq (by simp [schur])

theorem line_error [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    schur ((deltaT n dt + e • 1) * line n dt T e - 1) ≤ err (1/T) dt e := by
  rw [line_equation ht hd hn,add_sub_right_comm,show
    decay dt e • (1 : Matrix (Fin n) (Fin n) ℝ) - 1 = (decay dt e - 1) • 1 by
      rw [sub_smul,one_smul]]
  apply le_trans (schur_add _ _)
  rw [schur_scale,schur_scale,schur_one,mul_one,err]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (line_card ht hd hn e) (abs_nonneg _))

theorem line_lag [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    schur (dt • (deltaT n dt * line n dt T e)) ≤ lag (1/T) dt e := by
  rw [diff_line ht hd hn,schur_scale,lag]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_trans (schur_sub _ _)
  rw [schur_scale,schur_scale,schur_one,mul_one]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (line_card ht hd hn e) (abs_nonneg _))

end Mesh

end Kondo
