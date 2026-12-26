module

public import Kondo.WalkLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

def mixed (X : Matrix V V ℝ) (v w : V → ℝ) := v ⬝ᵥ (X *ᵥ w)

theorem permute (σ : Equiv.Perm V) (f : V → ℝ) : σ.permMatrix ℝ *ᵥ f = f ∘ σ := by
  funext i
  simp [Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Matrix.mulVec,dotProduct]

theorem move (hp : P ∈ doublyStochastic ℝ V)
    (hh : ∀ σ : Equiv.Perm V, |mixed X v (w ∘ σ)| ≤ c) :
    |mixed X v (P *ᵥ w)| ≤ c := by
  obtain ⟨p,hp',hs,rfl⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
  simp only [mixed,Matrix.sum_mulVec,Matrix.smul_mulVec,permute,Matrix.mulVec_sum,
    Matrix.mulVec_smul,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht := sum_le_sum (s := univ) fun σ _ =>
    mul_le_mul_of_nonneg_left (hh σ) (hp' σ)
  rw [← Finset.sum_mul,hs,one_mul] at ht
  simp only [abs_mul,abs_of_nonneg (hp' _)]
  exact ht

end Diffusion

end Kondo
