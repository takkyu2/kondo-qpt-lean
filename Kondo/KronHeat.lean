module

public import Kondo.KronMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

def flatten (I : Type) : Matrix I I ℝ ≃ₗ[ℝ] (I × I → ℝ) where
  toFun X i := X i.1 i.2
  invFun v := Matrix.of fun i j => v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq I] in
theorem action (A B X : Matrix I I ℝ) :
    (A ⊗ₖ B) *ᵥ flatten I X = flatten I (A * X * Bᵀ) := by
  ext ⟨i,j⟩
  change (∑ k : I × I, (A ⊗ₖ B) (i,j) k * X k.1 k.2) = (A * X * Bᵀ) i j
  rw [Fintype.sum_prod_type,Matrix.mul_apply]
  simp only [kronecker_apply,Matrix.mul_apply,Finset.sum_mul,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem drift_action (A B X : Matrix I I ℝ) :
    drift A B *ᵥ flatten I X = flatten I (A * X + X * Bᵀ) := by
  rw [drift,add_mulVec,action,action,transpose_one,mul_one,one_mul,map_add]

theorem conjugate_eq {A : Matrix D D ℝ} {B : Duo I} (e : (D → ℝ) ≃ₗ[ℝ] Matrix I I ℝ)
    (h : ∀ x, flatten I (e (A *ᵥ x)) = B *ᵥ flatten I (e x)) :
    iso (e.trans (flatten I)) A = B := iso_eq _ h

end Choi

end Kondo
