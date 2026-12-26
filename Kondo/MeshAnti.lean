module

public import Kondo.MeshRotation

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

def jump (n : ℕ) (dt : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if j.val < i.val then dt/2 else -dt/2

theorem jump_abs (hd : 0 < dt) (i j : Fin n) : |jump n dt i j| = dt/2 := by
  simp only [jump,of_apply]
  split <;> rw [abs_div] <;> simp [abs_of_pos hd]

theorem jump_eq (n : ℕ) (dt : ℝ) : (turn n - 1) * jump n dt = dt • 1 := by
  ext i j
  rw [sub_mul,one_mul,Matrix.sub_apply,turn_mul,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  simp only [jump,of_apply,next_val,wrap,Fin.ext_iff]
  split_ifs <;> first | omega | ring

end Mesh

end Kondo
