module

public import Kondo.QuadStrip

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A X Y : Op V} {g u a t r : ℝ}

def slabCenter (o : V → ℕ) (A : Op V) (a : ℝ) (f : V → ℝ) :=
  center (-A) (leg o) (ordering (Label V)) (a/2) (strengths ((a^2)⁻¹ • f))

theorem slab_center (o : V → ℕ) (A : Op V) (a : ℝ) (f : V → ℝ) :
    let B := slabHeat A (-(a/2))
    slabCenter o A a f = Bᵀ * slabStep o A a f * B := by
  rw [slabCenter,center_eq,smul_neg,neg_smul,neg_neg]
  simp only [slabHeat,neg_neg,slabStep,stepOp]

theorem slab_undress (o : V → ℕ) (hA : Aᵀ = A) (a : ℝ) (f : V → ℝ) :
    let B := slabHeat A (a/2)
    slabStep o A a f = B * slabCenter o A a f * B := by
  rw [slabStep,stepOp,center_undress,smul_neg,← neg_smul]
  exact congrArg (fun M => M * slabCenter o A a f * slabHeat A (a/2)) (slabHeat_t hA _)

theorem center_linear (o : V → ℕ) (hA : Aᵀ = A) (a : ℝ) (w : V → ℝ) :
    linearGram (-A) (leg o) (ordering (Label V)) (a/2) (strengths w) =
      a^2 • plane A o a w := by
  let B := slabHeat A (-(a/2))
  have hx := congrArg (fun M => Bᵀ * M * B) (slope_sum o hA (a/2) w)
  have h1 : B * slabHeat A (a/2) = 1 := by
    simp only [B,slabHeat,neg_neg,neg_smul,exp_cancel']
  have h2 : slabHeat A (a/2) * B = 1 := by
    simp only [B,slabHeat,neg_neg,neg_smul,exp_cancel]
  change _ * _ * _ = _ * _ * _ at hx
  rw [show 2 * (a/2) = a by ring,slabHeat_t hA (-(a/2)),
    mul_smul_comm,smul_mul_assoc,← mul_assoc B _ (slabHeat A _),← mul_assoc B (slabHeat A _),
    h1,one_mul,mul_assoc (plane _ _ _ _),h2,mul_one] at hx
  rw [← hx,linearGram]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  rw [oneGram,singletonFlow,strip_zero,transpose_mul]
  simp only [B,slabHeat,neg_neg,smul_neg,neg_smul,← Matrix.exp_transpose,transpose_smul,hA,mul_assoc]

end Pulse

end Kondo
