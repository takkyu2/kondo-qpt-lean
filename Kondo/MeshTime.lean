module

public import Kondo.MeshRotation
public import Kondo.MeshSchur

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

def deltaT (n : ℕ) (dt : ℝ) := (1/dt) • (turn n - 1)
def lap (n : ℕ) (dt : ℝ) := (deltaT n dt)ᵀ * deltaT n dt

theorem turn_schur (n : ℕ) : schur (turn n) ≤ 1 := by
  apply schur_bound <;> apply from_vec zero_le_one <;> intro f i
  · rw [turn_vec,abs_mul,one_mul,show |wrap i| = 1 from by simp [wrap];split <;> simp,one_mul]
    exact at_le _ _
  rw [retreat_vec,abs_mul,one_mul,show |wrap ((finRotate n).symm i)| = 1 from by
    unfold wrap;split <;> simp,one_mul]
  exact at_le _ _

theorem delta_trans (n : ℕ) (dt : ℝ) :
    (deltaT n dt)ᵀ = -((turn n)ᵀ * deltaT n dt) := by
  rw [deltaT,transpose_smul,transpose_sub,transpose_one,mul_smul_comm,mul_sub,turn_left,
    mul_one,← neg_sub (turn n)ᵀ (1 : Matrix (Fin n) (Fin n) ℝ),smul_neg,neg_neg]

theorem delta_normal (n : ℕ) (dt : ℝ) :
    deltaT n dt * (deltaT n dt)ᵀ = (deltaT n dt)ᵀ * deltaT n dt := by
  simp only [deltaT,transpose_smul,transpose_sub,transpose_one,smul_mul_assoc,mul_smul_comm]
  simp only [sub_mul,mul_sub,turn_left,turn_right,one_mul,mul_one]
  congr 2
  abel

theorem lap_form (n : ℕ) (dt : ℝ) :
    lap n dt = (1/dt)^2 • ((1-turn n)+(1-(turn n)ᵀ)) := by
  simp only [lap,deltaT,transpose_smul,transpose_sub,transpose_one,smul_mul_assoc,
    mul_smul_comm,smul_smul,← sq]
  rw [sub_mul,mul_sub,turn_left,one_mul,mul_one]
  congr 1
  abel

theorem delta_sum (n : ℕ) (hd : 0 < dt) :
    (deltaT n dt)ᵀ + deltaT n dt = (-dt) • lap n dt := by
  rw [lap_form,smul_smul,show -dt * (1/dt)^2 = -(1/dt) by field_simp,neg_smul,
    deltaT,transpose_smul,transpose_sub,transpose_one,← smul_add,← smul_neg]
  congr 1
  abel

theorem lap_comm (n : ℕ) (dt : ℝ) : deltaT n dt * lap n dt = lap n dt * deltaT n dt := by
  rw [lap,← mul_assoc,delta_normal]

theorem lap_sym (n : ℕ) (dt : ℝ) : (lap n dt)ᵀ = lap n dt := by
  rw [lap,transpose_mul,transpose_transpose]

end Mesh

end Kondo
