module

public import Kondo.WalkEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Joint

open Real

variable {V : Type} [Fintype V] [DecidableEq V] {A B X Z : Matrix V V ℝ}
  {a b x v : V → ℝ} {c t r : ℝ} {i j : V}

theorem same (h : Commute B A) (L : Levels B) (i j : V) (hij : L.rep A i j ≠ 0) :
    L.e i = L.e j := by
  have hh := congrArg L.rep h.eq
  rw [L.rep_mul,L.rep_mul,L.rep_self] at hh
  have ht := congrArg (fun X : Matrix V V ℝ => X i j) hh
  rw [diagonal_mul,mul_diagonal,mul_comm _ (L.e j)] at ht
  exact mul_right_cancel₀ hij ht

theorem rows (L : Levels B) (M : Levels (A+t • B)) :
    L.rep A * (L.Uᵀ*M.U) = (L.Uᵀ*M.U) * diagonal M.e - t • (diagonal L.e * (L.Uᵀ*M.U)) := by
  have he : L.rep (A+t • B) * (L.Uᵀ*M.U) = (L.Uᵀ*M.U) * diagonal M.e := by
    simp only [Levels.rep_eq,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L.U L.Uᵀ,L.right,one_mul,M.eigen]
  rw [map_add,map_smul,L.rep_self,add_mul,smul_mul_assoc] at he
  exact eq_sub_of_add_eq he

theorem component (L : Levels B) (M : Levels (A+t • B)) (j i : V) :
    (L.rep A *ᵥ (L.Uᵀ*M.U).col j) i =
      (M.e j-t*L.e i)*(L.Uᵀ*M.U) i j := by
  change (L.rep A * (L.Uᵀ*M.U)) i j = _
  rw [rows L M,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul]
  ring

end Joint

end Kondo
