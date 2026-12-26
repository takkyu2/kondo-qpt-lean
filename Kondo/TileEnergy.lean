module

public import Kondo.TileBonds

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

theorem perturbed {K : V → V → ℝ} {b : ℝ}
    (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i) (η : V → ℝ)
    (g u h : ℝ) (ht : 0 < T) (hb : ∀ f : V → V → ℝ, (∀ i j, |f i j| ≤ 2) →
      |eval J f - eval K f| ≤ b) :
    let F := fun J => free (H (ordering V) J g u - h • M η) T
    |F J - F K| ≤ b := by
  let X := fun J => H (ordering V) J g u - h • M η
  have h₀ : (M η)ᵀ = M η := by simp only [M,Matrix.transpose_sum,transpose_smul,lift_transpose,z_trans]
  have h₁ : (X J)ᵀ = X J := by unfold X; rw [transpose_sub,transpose_smul,h₀,H_trans _ _ _ _ hj]
  have h₂ : (X K)ᵀ = X K := by unfold X; rw [transpose_sub,transpose_smul,h₀,H_trans _ _ _ _ hk]
  have hq (ω : Op V →ₗ[ℝ] ℝ) (hw : State ω) : |ω (X K-X J)| ≤ b := by
    have he : ω (X K-X J) = eval J (obs ω) - eval K (obs ω) := by
      simp only [X,H,map_sub,map_add,eval_kinetic]
      ring
    rw [he]
    exact hb _ (obs_le hw)
  have h₃ := (abs_le.mp (hq _ (FilterSpin.grand_state h₁ ht))).2
  have h₄ := (abs_le.mp (hq _ (FilterSpin.grand_state h₂ ht))).1
  have ht' := tangent h₂ h₁ ht
  rw [← neg_sub,map_neg] at ht'
  change |free (X J) T-free (X K) T| ≤ b
  rw [abs_le]
  constructor <;> linarith only [h₃,h₄,tangent h₁ h₂ ht,ht']

end Tiling

end Kondo
