module

public import Kondo.BitDuhamel
public import Kondo.BitSlope

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold Clifford Mirror

variable {V : Type} [Fintype V] {A : Op V} (o : V → ℕ)

def plane (A : Op V) (o : V → ℕ) (a : ℝ) (f : V → ℝ) :=
  ∑ i, f i • Slab.slab A o a i

def slabHeat (A : Op V) (t : ℝ) := exp ((-t) • A)

theorem slabHeat_t (ha : Aᵀ = A) (t : ℝ) : (slabHeat A t)ᵀ = slabHeat A t := by
  rw [slabHeat,← Matrix.exp_transpose,transpose_smul,ha]

theorem half_sq (ha : Aᵀ = A) (t : ℝ) (j : Label V) :
    let F := historyOp (ordering (Label V)) (-A) (leg o) t (singleBit j)
    let X := Slab.halfLine A (leg o j) (-(2*t))
    Fᵀ * F = t^2 • (slabHeat A t * (Xᵀ * X) * slabHeat A t) := by
  dsimp only
  rw [leg_formula]
  simp only [slabHeat,transpose_smul,transpose_mul,← Matrix.exp_transpose,transpose_smul,
    ha,smul_mul_assoc,mul_smul_comm,mul_assoc,smul_smul,sq]

theorem slope_sum (ha : Aᵀ = A) (t : ℝ) (w : V → ℝ) :
    (∑ j, strengths w j •
      ((historyOp (ordering (Label V)) (-A) (leg o) t (singleBit j))ᵀ *
        historyOp (ordering (Label V)) (-A) (leg o) t (singleBit j))) =
    (2*t)^2 • (slabHeat A t * plane A o (2*t) w * slabHeat A t) := by
  have he : (2*t)^2 = t^2 * 4 := by ring
  rw [he,mul_smul,← Matrix.smul_mul (4:ℝ),← Matrix.mul_smul (slabHeat A t) (4:ℝ),plane,← pair_sum ha o]
  simp only [Finset.mul_sum,Finset.sum_mul,Finset.smul_sum,mul_smul_comm,smul_mul_assoc,
    half_sq o ha t]
  exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem step_deriv (ha : Aᵀ = A) (t : ℝ) (w : V → ℝ) :
    HasDerivAt (fun s : ℝ => stepOp o A t (s • w))
      ((2*t)^2 • (slabHeat A t * plane A o (2*t) w * slabHeat A t)) 0 := by
  have hs (s : ℝ) : strengths (s • w) = s • strengths w := by
    ext; simp [strengths,mul_left_comm]
  simp_rw [stepOp,hs]
  rw [← slope_sum o ha]
  exact transfer_deriv _ _ _ _ _

end Pulse

end Kondo
