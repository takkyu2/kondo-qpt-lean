module

public import Kondo.MeshTime
public import Kondo.MeshAnti

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem jump_right (n : ℕ) (hd : 0 < dt) : deltaT n dt * jump n dt = 1 := by
  rw [deltaT,smul_mul_assoc,jump_eq,smul_smul,one_div,inv_mul_cancel₀ hd.ne',one_smul]

theorem jump_left (n : ℕ) (hd : 0 < dt) : jump n dt * deltaT n dt = 1 :=
  mul_eq_one_comm.mp (jump_right n hd)

theorem jump_bound (hd : 0 < dt) (hn : (n:ℝ)*dt = β) : schur (jump n dt) ≤ β := by
  have hb : 0 ≤ β := hn ▸ (by positivity : (0:ℝ) ≤ n*dt)
  apply schur_bound <;> apply from_rows hb <;> intro i <;>
    simp only [transpose_apply,jump_abs hd,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] <;>
    linarith only [hn,hb]

end Mesh

end Kondo
