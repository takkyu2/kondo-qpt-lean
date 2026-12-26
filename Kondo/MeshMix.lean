module

public import Kondo.MeshModal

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

def mix (E : Levels H) (a : V → ℝ) := E.U * diagonal a * E.Uᵀ

theorem mix_entry (E : Levels H) (a : V → ℝ) (x y : V) :
    mix E a x y = ∑ k, E.U x k * E.U y k * a k := by
  rw [mix,Matrix.mul_apply]
  exact sum_congr rfl fun k _ => by rw [Matrix.mul_diagonal,transpose_apply];ring

theorem mix_mul (E : Levels H) (a b : V → ℝ) :
    mix E a * mix E b = mix E (fun k => a k * b k) := by
  simp only [mix,mul_assoc]
  rw [← mul_assoc E.Uᵀ E.U,E.left,one_mul,← mul_assoc (diagonal a),diagonal_mul_diagonal]

omit [DecidableEq I] in
theorem modal_mul (E : Levels H) (F G : V → Matrix I I ℝ) :
    modal E F * modal E G = modal E (fun k => F k * G k) := by
  have hh (i j : I) (x y : V) (F : V → Matrix I I ℝ) :
      modal E F (i,x) (j,y) = mix E (fun k => F k i j) x y := (mix_entry _ _ _ _).symm
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [hh]
  have he (l : I) :
      (∑ z, mix E (fun k => F k i l) x z * mix E (fun k => G k l j) z y) =
      mix E (fun k => F k i l * G k l j) x y := by rw [← Matrix.mul_apply,mix_mul]
  simp only [he]
  simp only [mix_entry,Matrix.mul_apply,Finset.mul_sum]
  exact sum_comm

omit [Fintype I] [DecidableEq I] in
theorem modal_add (E : Levels H) (F G : V → Matrix I I ℝ) :
    modal E F + modal E G = modal E (fun k => F k + G k) := by
  ext i j
  simp [modal,mul_add,sum_add_distrib]

omit [Fintype I] [DecidableEq I] in
theorem modal_smul (E : Levels H) (r : ℝ) (F : V → Matrix I I ℝ) :
    r • modal E F = modal E (fun k => r • F k) := by
  ext i j
  simp only [modal,of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact sum_congr rfl fun k _ => by ring

end Mesh

end Kondo
