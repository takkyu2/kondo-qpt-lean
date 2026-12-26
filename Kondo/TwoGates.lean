module

public import Kondo.Bands

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

theorem gate_dot (T : ℝ) (ν x y : I → ℝ) :
    gate T ν x ⬝ᵥ gate T ν y = ∑ i, x i * y i * fermi T (ν i) := by
  apply sum_congr rfl
  intro i _
  unfold gate
  linear_combination x i * y i * Real.sq_sqrt (f_pos T (ν i))

theorem gate_orth (T : ℝ) (ν x y : I → ℝ) (h : x ⬝ᵥ y = 0) :
    gate T ν x ⬝ᵥ gate T ν y = -(gate T (-ν) x ⬝ᵥ gate T (-ν) y) := by
  rw [eq_neg_iff_add_eq_zero,gate_dot,gate_dot,← sum_add_distrib,← h]
  apply sum_congr rfl
  intro i _
  rw [Pi.neg_apply,fermi_reflect]
  ring

theorem paired {ν : I → ℝ} {e y : V → ℝ} {C : Matrix I V ℝ}
    {T R : ℝ} (x : I → ℝ) (hx : ∀ z, x ⬝ᵥ (C *ᵥ z) = 0)
    (hp : size (gate T ν (C *ᵥ band e y)) ≤ R)
    (hn : size (gate T (-ν) (C *ᵥ band (-e) y)) ≤ R) :
    |gate T ν x ⬝ᵥ gate T ν (C *ᵥ y)| ≤ Real.sqrt 2 * size x * R := by
  rw [← band_sum e y, mulVec_add,gate_add,dotProduct_add,
    gate_orth T ν x _ (hx (band (-e) y))]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have hp' := (dot_le _ _).trans (mul_le_mul_of_nonneg_left hp (nonneg (gate T ν x)))
  have hn' := (dot_le _ _).trans (mul_le_mul_of_nonneg_left hn (nonneg (gate T (-ν) x)))
  refine (add_le_add hp' hn').trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (gate_pair _ _ _) ((nonneg _).trans hp)

end Flow

end Kondo
