module

public import Kondo.ChoiPow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker

namespace Kondo

namespace Choi

variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq D] [DecidableEq I]

variable (f : (D → ℝ) ≃ₗ[ℝ] (I → ℝ))

def move := LinearMap.toMatrix' f.toLinearMap

omit [Fintype I] [DecidableEq I] in
theorem move_apply (x : D → ℝ) : move f *ᵥ x = f x := LinearMap.toMatrix'_mulVec _ _

theorem move_id : move f * move f.symm = 1 := by
  apply mulVec_injective
  funext x
  rw [← mulVec_mulVec,move_apply,move_apply,LinearEquiv.apply_symm_apply,one_mulVec]

def iso : Matrix D D ℝ →ₐ[ℝ] Matrix I I ℝ where
  toFun A := move f * A * move f.symm
  map_one' := by rw [Matrix.mul_one,move_id]
  map_mul' A B := by
    have he : move f.symm * move f = 1 := move_id f.symm
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (move f.symm) (move f),he,Matrix.one_mul]
  map_zero' := by rw [Matrix.mul_zero,Matrix.zero_mul]
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul]
  commutes' r := by rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,move_id]

theorem iso_apply (A : Matrix D D ℝ) (x : D → ℝ) :
    iso f A *ᵥ f x = f (A *ᵥ x) := by
  change (move f * A * move f.symm) *ᵥ f x = _
  rw [← mulVec_mulVec,← mulVec_mulVec,move_apply,move_apply,LinearEquiv.symm_apply_apply]

theorem iso_eq {A : Matrix D D ℝ} {B : Matrix I I ℝ}
    (h : ∀ x, f (A *ᵥ x) = B *ᵥ f x) : iso f A = B := by
  apply mulVec_injective
  funext y
  obtain ⟨x,rfl⟩ := f.surjective y
  exact (iso_apply f A x).trans (h x)

theorem iso_trace (A : Matrix D D ℝ) : trace (iso f A) = trace A := by
  change trace (move f * A * move f.symm) = _
  have he : move f.symm * move f = 1 := move_id f.symm
  rw [trace_mul_cycle,he,Matrix.one_mul]

open scoped Matrix.Norms.Operator

theorem iso_exp (A : Matrix D D ℝ) :
    iso f (NormedSpace.exp A) = NormedSpace.exp (iso f A) :=
  NormedSpace.map_exp (iso f) (iso f).toLinearMap.continuous_of_finiteDimensional A

end Choi

end Kondo
