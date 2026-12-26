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

omit [DecidableEq V] in
theorem reconstruct (h : Eigen K U e) (hw : ∀ j, A *ᵥ U j = a j • U j) (i j : V) :
    (∑ k, a k * (U k i*U k j)) = A i j := by
  have he (k : V) : a k * U k i = ∑ m, A i m * U k m := (congrFun (hw k) i).symm
  simp only [← mul_assoc,he,Finset.sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← Finset.mul_sum,h.2.1,mul_ite,mul_zero,mul_one,sum_ite_eq',
    mem_univ,↓reduceIte]

omit [DecidableEq V] in
theorem collect (h : Eigen K U e) (hw : ∀ j, A *ᵥ U j = a j • U j)
    (η : V → ℝ) (hw' : State ω) :
    (∑ i, a i*Readout.mass η ω (U i)) = trace (A*spin η ω) := by
  rw [wsum]
  simp only [reconstruct h hw,trace,diag_apply,Matrix.mul_apply,spin,Matrix.of_apply]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_comm (η j)]
  rw [hw'.spin_form.2.1 i j]

end Joint

end Kondo
