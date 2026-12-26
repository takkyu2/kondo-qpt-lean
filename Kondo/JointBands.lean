module

public import Kondo.WalkLarge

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

open Diffusion Readout
variable {K U : V → V → ℝ} {T : Matrix V V ℝ} {e τ η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {n : ℕ} {q d g : ℝ}

def Bands (K : V → V → ℝ) (T : Matrix V V ℝ) (U : V → V → ℝ) (e τ : V → ℝ) : Prop :=
  Eigen K U e ∧ ∀ i, (T^2) *ᵥ U i = τ i • U i

omit [DecidableEq V] in
theorem free_action (h : Regular K c) (he : Eigen K U e) (j : V) :
    (Matrix.of K) *ᵥ U j = (c-e j) • U j := by
  funext i
  have hx := he.2.2 j i
  simp only [mul_sub,sum_sub_distrib,← Finset.sum_mul,h.row] at hx
  simp only [Matrix.mulVec,dotProduct,Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  linarith only [hx]

theorem power (h : Bands K T U e τ) (n : ℕ) (j : V) :
    (T^(2*n)) *ᵥ U j = (τ j)^n • U j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,pow_add,← mulVec_mulVec,h.2,Matrix.mulVec_smul,ih,smul_smul,pow_succ']

theorem normal_action (h : Regular K c) (he : Bands K T U e τ) (j : V) :
    Diffusion.normal K c *ᵥ U j = (1-e j/c) • U j := by
  rw [Diffusion.normal,smul_mulVec,free_action h he.1,smul_smul,inv_mul_eq_div,sub_div,div_self h.pos.ne']

theorem weights (h : Regular K c) (he : Bands K T U e τ) (n : ℕ) (j : V) :
    (Diffusion.normal K c * T^(2*n) * Diffusion.normal K c) *ᵥ U j =
      ((1-e j/c)^2*(τ j)^n) • U j := by
  rw [← mulVec_mulVec,← mulVec_mulVec,normal_action h he,Matrix.mulVec_smul,power he,
    Matrix.mulVec_smul,Matrix.mulVec_smul,normal_action h he,smul_smul,smul_smul]
  congr 1
  ring

end Joint

end Kondo
