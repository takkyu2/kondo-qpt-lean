module

public import Kondo.TightLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem fee (hg : 0 < g) (hu : 0 ≤ u) (hu' : u ≤ g/8)
    (ha : 0 ≤ a) (ha' : a ≤ 1/1400) :
    a*12.1 < 1 ∧ Slab.mixFee a 12.1 6 g u (0.094*g) ≤ 11.5*g*a^2 := by
  have hp : a*12.1 < 1 := by linarith
  have hq : a*(6/2) < 1 := by linarith
  have he : 1/(1-a*12.1)^2-1 ≤ 25*a := by
    rw [sub_le_iff_le_add,div_le_iff₀ (pow_pos (sub_pos.mpr hp) _)]
    have hx : 2*12.1 - a*12.1^2 ≤ 25*(1-a*12.1)^2 := by
      linarith only [ha',sq_nonneg a]
    linarith only [mul_le_mul_of_nonneg_left hx ha]
  have hf : (a*(6/2))^2/(1-a*(6/2)) ≤ 9.2*a^2 := by
    rw [div_le_iff₀ (sub_pos.mpr hq)]
    have hx : ((6:ℝ)/2)^2 ≤ 9.2*(1-a*(6/2)) := by linarith only [ha']
    linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg a)]
  refine ⟨hp,?_⟩
  unfold Slab.mixFee Slab.tailFee
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ a*(3*g/4+u/2) by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ 0.094*g by positivity),
    mul_le_mul_of_nonneg_right hu' (sq_nonneg a),show 0 ≤ g*a^2 by positivity]

end Rep

end Kondo
