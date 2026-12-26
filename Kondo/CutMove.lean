module

public import Kondo.TailMove

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

theorem distK_nn (J K : V → V → ℝ) : 0 ≤ distK J K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem diffSq_nn (J K : V → V → ℝ) : 0 ≤ diffSq J K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem cut_abs (J K : V → V → ℝ) (d : ℝ) (i j : V) :
    2 * |freeK J d i j - freeK K d i j| ≤
      |freeTail J d i j - freeTail K d i j| +
      |freeTail J (2*d) i j - freeTail K (2*d) i j| := by
  unfold freeK
  norm_num
  rw [← sub_div,abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi),← mul_div_assoc,
    div_le_iff₀ (by positivity), sub_sub_sub_comm,← mul_sub]
  have hh := abs_sub (2*(freeTail J d i j-freeTail K d i j))
    (freeTail J (2*d) i j-freeTail K (2*d) i j)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
  nlinarith [Real.pi_gt_three,abs_nonneg (freeTail J d i j-freeTail K d i j),
    abs_nonneg (freeTail J (2*d) i j-freeTail K (2*d) i j)]

theorem kernel_diff (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i)
    (hd : 0 < d) (ht : 0 < t) :
    distK (freeK J d) (freeK K d) ≤
      2*t*Fintype.card V/d + t⁻¹*diffSq J K / (3*d^3) := by
  have h1 := shift_tail hj hk hd ht
  have h2 := shift_tail hj hk (d := 2*d) (by positivity) ht
  have h3 := h2.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) hd (by linarith : d ≤ 2*d))
    (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (diffSq_nn J K)) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le (by linarith : d ≤ 2*d) _) (by norm_num))))
  have hs := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => cut_abs J K d i j
  simp only [← Finset.mul_sum,sum_add_distrib] at hs
  unfold distK at *
  linarith

end Mirror

end Kondo
