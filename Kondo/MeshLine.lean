module

public import Kondo.MeshFermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem turn_line (ht : 0 < T) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    turn n * line n dt T e =
      decay dt e • line n dt T e + (dt*decay dt e) • 1 := by
  ext i j
  rw [turn_mul,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply,mul_ite,mul_one,mul_zero]
  by_cases hi : i.val+1 = n
  · exact next_wrap ht hn e hi j
  exact next_inner dt T e hi j

theorem diff_line (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    deltaT n dt * line n dt T e =
      decay dt e • 1 - slope dt e • line n dt T e := by
  rw [deltaT,smul_mul_assoc,sub_mul,one_mul,turn_line ht hn,smul_sub,smul_add,smul_smul,smul_smul,
    show 1/dt*(dt*decay dt e) = decay dt e by field_simp,
    show 1/dt*decay dt e = 1/dt-slope dt e by unfold slope;ring,sub_smul]
  abel

theorem line_equation (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ) :
    (deltaT n dt + e • 1) * line n dt T e =
    decay dt e • 1 + (e-slope dt e) • line n dt T e := by
  rw [add_mul,diff_line ht hd hn,smul_mul_assoc,one_mul,sub_smul]
  abel

end Mesh

end Kondo
