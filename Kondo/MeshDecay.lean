module

public import Kondo.MeshLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem turn_iso (A : Matrix (Fin n) (Fin n) ℝ) : schur (turn n * A) = schur A := by
  have h := schur_prod (turn_schur n) (le_refl (schur A))
  have ht : schur (turn n)ᵀ ≤ 1 := by rw [schur_sym];exact turn_schur n
  have h' := schur_prod ht (le_refl (schur (turn n * A)))
  rw [← mul_assoc,turn_left,one_mul,one_mul] at h'
  exact le_antisymm (h.trans_eq (one_mul _)) h'

theorem line_slope [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (e : ℝ) : |slope dt e| * schur (line n dt T e) ≤ decay dt e := by
  let A := line n dt T e
  have he : 0 < decay dt e := Real.exp_pos _
  have hp : turn n * A = decay dt e • A + (dt*decay dt e) • 1 := turn_line ht hn e
  have hu := schur_add (decay dt e • A) ((dt*decay dt e) • 1)
  rw [← hp,turn_iso,schur_scale,schur_scale,abs_of_pos he,abs_of_pos (mul_pos hd he),
    schur_one,mul_one] at hu
  have hl : decay dt e • A = turn n * A + (-(dt*decay dt e)) • 1 := by
    rw [hp,neg_smul,add_neg_cancel_right]
  have hv := schur_add (turn n * A) ((-(dt*decay dt e)) • 1)
  rw [← hl,schur_scale,turn_iso,schur_scale,abs_of_pos he,abs_neg,abs_of_pos (mul_pos hd he),
    schur_one,mul_one] at hv
  rw [slope,abs_div,abs_of_pos hd,div_mul_eq_mul_div,div_le_iff₀ hd]
  change |1-decay dt e| * schur A ≤ _
  rcases le_total (decay dt e) 1 with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith only [hu]
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  linarith only [hv]

end Mesh

end Kondo
