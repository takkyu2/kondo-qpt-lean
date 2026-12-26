module

public import Kondo.CeilSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {P Q : Matrix I I ℝ}
  {α β : ℝ} {f : I → ℝ}

/-- Maximum principle for a nonnegative matrix with row sums at most a half. -/
theorem min_principle (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1/2)
    (hf : ∀ i, 0 ≤ ((1-P) *ᵥ f) i) (i : I) : 0 ≤ f i := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ f ⟨i,mem_univ _⟩
  by_contra! hi
  have hv := hx i (mem_univ _)
  have hs : (∑ j, P x j)*f x ≤ (P *ᵥ f) x := by
    rw [Finset.sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hx j (mem_univ _)) (hn x j)
  have h := hf x
  rw [Matrix.sub_mulVec,one_mulVec,Pi.sub_apply] at h
  linarith only [h,hs,hi,hv,mul_le_mul_of_nonpos_right (hr x) (by linarith : f x ≤ 0)]

theorem min_unit (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1/2) :
    IsUnit (1-P).det := by
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro u v h
  funext i
  have hl : 0 ≤ (u-v) i := min_principle hn hr (by simp [Matrix.mulVec_sub,h]) i
  have hh : 0 ≤ (v-u) i := min_principle hn hr (by simp [Matrix.mulVec_sub,h]) i
  exact le_antisymm (sub_nonneg.mp hh) (sub_nonneg.mp hl)

theorem min_law (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1/2) :
    (1-P)⁻¹ = 1 + P*(1-P)⁻¹ := by
  have h := Matrix.mul_nonsing_inv (1-P) (min_unit hn hr)
  rw [sub_mul,one_mul] at h
  exact sub_eq_iff_eq_add.mp h

theorem min_pos (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1/2) (i j : I) :
    0 ≤ (1-P)⁻¹ i j := by
  change 0 ≤ (((1-P)⁻¹).col j) i
  rw [← Matrix.mulVec_single_one]
  apply min_principle hn hr
  intro x
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (min_unit hn hr),one_mulVec,Pi.single_apply]
  split <;> norm_num

theorem min_row (hn : ∀ i j, 0 ≤ P i j) (hr : ∀ i, ∑ j, P i j ≤ 1/2) (i : I) :
    ∑ j, (1-P)⁻¹ i j ≤ 2 := by
  let u : I → ℝ := fun _ => 1
  have h := min_principle hn hr (f := (fun _ => 2) - (1-P)⁻¹ *ᵥ u) (by
    intro x
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (min_unit hn hr),
      one_mulVec,Matrix.sub_mulVec,one_mulVec,Pi.sub_apply,Pi.sub_apply]
    simp only [Matrix.mulVec,dotProduct,u,← Finset.sum_mul]
    linarith [hr x]) i
  simpa [Matrix.mulVec,dotProduct,u,sub_nonneg] using h

end Gas

end Kondo
