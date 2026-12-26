module

public import Kondo.MeshKron

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {H : Matrix V V ℝ}

def modal (E : Levels H) (F : V → Matrix I I ℝ) : Matrix (I × V) (I × V) ℝ :=
  Matrix.of fun x y => ∑ k, E.U x.2 k * E.U y.2 k * F k x.1 y.1

theorem orth_cols (E : Levels H) (k l : V) : (∑ i, E.U i k * E.U i l) = if k=l then 1 else 0 := by
  rw [← Matrix.one_apply (α:=ℝ),← E.left]
  rfl

theorem orth_rows (E : Levels H) (i j : V) : (∑ k, E.U i k * E.U j k) = if i=j then 1 else 0 := by
  rw [← Matrix.one_apply (α:=ℝ),← E.right]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem modal_trans (E : Levels H) (F : V → Matrix I I ℝ) :
    (modal E F)ᵀ = modal E (fun k => (F k)ᵀ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [modal,transpose_apply,of_apply,mul_comm (E.U y _)]

omit [Fintype I] [DecidableEq I] in
theorem modal_along (E : Levels H) (A : Matrix I I ℝ) :
    modal E (fun _ => A) = along V A := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [modal,of_apply,← Finset.sum_mul,orth_rows,along,kronecker_apply,Matrix.one_apply]
  rw [mul_comm]

omit [Fintype I] in
theorem modal_one (E : Levels H) :
    modal E (fun _ => (1 : Matrix I I ℝ)) = 1 := by
  rw [modal_along,along,one_kronecker_one]

theorem modal_across (I : Type) [Fintype I] [DecidableEq I] (E : Levels H) :
    modal E (fun k => E.e k • (1 : Matrix I I ℝ)) = across I H := by
  have he : E.U * diagonal E.e * E.Uᵀ = H := by
    rw [← E.eigen,mul_assoc,E.right,mul_one]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [modal,of_apply,Matrix.smul_apply,smul_eq_mul,across,kronecker_apply]
  conv_rhs => rw [← he,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  ring

end Mesh

end Kondo
