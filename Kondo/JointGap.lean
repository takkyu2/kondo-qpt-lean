module

public import Kondo.WalkEstimate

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

omit [DecidableEq V] in
theorem large_step (hr : 0 ≤ r) (b : V → ℝ) :
    ∃ t : ℝ, ∀ i j, b i ≠ b j → 2*r < |t*(b i-b j)| := by
  let z := fun i j => 2*r/|b i-b j|
  have hz (i j) : 0 ≤ z i j := by unfold z; positivity
  let t := 1 + ∑ i, ∑ j, z i j
  have ht : 0 < t := add_pos_of_pos_of_nonneg one_pos
    (sum_nonneg fun i _ => sum_nonneg fun j _ => hz i j)
  refine ⟨t,fun i j he => ?_⟩
  rw [abs_mul,abs_of_pos ht,← div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr he))]
  have hl : z i j ≤ ∑ k, ∑ l, z k l :=
    (single_le_sum (fun l _ => hz i l) (mem_univ j)).trans
      (single_le_sum (fun k _ => sum_nonneg fun l _ => hz k l) (mem_univ i))
  exact hl.trans_lt (lt_add_of_pos_left _ zero_lt_one)

omit [DecidableEq V] in
theorem inner_band (hX : ∀ i j, X i j ≠ 0 → b i = b j) (hr : ∀ i, ∑ j, |X i j| ≤ r)
    (hv : ∀ i, (X *ᵥ v) i = (c-t*b i)*v i) (hi : v i ≠ 0) :
    |c-t*b i| ≤ r := by
  let S := univ.filter (fun j => b j = b i)
  have hs : i ∈ S := by simp [S]
  obtain ⟨j,hj,hm⟩ := exists_max_image S (fun k => |v k|) ⟨i,hs⟩
  have hp : 0 < |v j| := (abs_pos.mpr hi).trans_le (hm i hs)
  have he : b j = b i := (mem_filter.mp hj).2
  apply le_of_mul_le_mul_right _ hp
  rw [← he,← abs_mul,← hv,Matrix.mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hr j) hp.le)
  rw [Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  by_cases h : X j k = 0
  · simp [h]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hm k
    (mem_filter.mpr ⟨mem_univ _,(hX _ _ h).symm.trans he⟩)) (abs_nonneg _)

end Joint

end Kondo
