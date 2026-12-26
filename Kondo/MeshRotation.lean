module

public import Kondo.MeshShift
public import Kondo.MeshNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

def wrap (i : Fin n) : ℝ := if i.val + 1 = n then -1 else 1

theorem wrap_sq (i : Fin n) : wrap i ^ 2 = 1 := by unfold wrap;split <;> norm_num

theorem next_val (i : Fin n) : (finRotate n i).val =
    if i.val + 1 = n then 0 else i.val + 1 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply]
    split
    next e =>
      have ei : i = Fin.last n := Fin.ext (by simpa using e)
      rw [ei,Fin.last_add_one,Fin.val_zero]
    next e =>
      exact Fin.val_add_one_of_lt (by rw [Fin.lt_def,Fin.val_last];omega)

def turn (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if finRotate n i = j then wrap i else 0

theorem turn_mul (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (turn n * A) i j = wrap i * A (finRotate n i) j := by
  simp [Matrix.mul_apply,turn,ite_mul]

theorem turn_vec (u : Fin n → ℝ) (i : Fin n) :
    (turn n *ᵥ u) i = wrap i * u (finRotate n i) := by
  simp [Matrix.mulVec,dotProduct,turn,ite_mul]

theorem retreat_vec (u : Fin n → ℝ) (i : Fin n) :
    ((turn n)ᵀ *ᵥ u) i = wrap ((finRotate n).symm i) * u ((finRotate n).symm i) := by
  simp only [Matrix.mulVec,dotProduct,turn,transpose_apply,of_apply,← Equiv.eq_symm_apply,ite_mul]
  simp

theorem turn_right (n : ℕ) : turn n * (turn n)ᵀ = 1 := by
  ext i j
  rw [turn_mul,transpose_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simpa [turn,← sq] using wrap_sq i
  simp [turn, h,Ne.symm h]

theorem turn_left (n : ℕ) : (turn n)ᵀ * turn n = 1 :=
  mul_eq_one_comm.mp (turn_right n)

end Mesh

end Kondo
