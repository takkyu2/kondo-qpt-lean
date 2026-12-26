module

public import Kondo.SlopeInt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

theorem kernel_gradient (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (f : V → ℝ) :
    (∑ i, ∑ j, (f i-f j)^2 * freeK J d i j) ≤ edges J f / (3*d^3) := by
  have hu := integral_bound (u := fun i j s => (f i-f j)^2 * ‖freeR J s i j‖^2)
    hd (fun i j => (tail_integrable hj hd i j).const_mul _) fun s hs =>
    pole_slope hj (hd.trans hs) f
  simp_rw [integral_const_mul] at hu
  apply le_trans _ hu
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change freeK J d i j ≤ freeTail J d i j
  unfold freeK
  rw [div_le_iff₀ (by positivity)]
  norm_num
  nlinarith [Real.pi_gt_three,tail_nonneg J (2*d) i j,tail_nonneg J d i j]

theorem freeK_nn (hj : ∀ i j, J i j = J j i) (hd : 0 < d) (i j : V) :
    0 ≤ freeK J d i j :=
  (div_nonneg (tail_nonneg J d i j) (by positivity)).trans (cutoff_min hj hd i j)

theorem scalar_move (ht : 0 < t) (a b : ℂ) :
    |‖a‖^2-‖b‖^2| - t*(‖a‖^2+‖b‖^2) ≤ t⁻¹ * ‖a-b‖^2 := by
  rw [inv_mul_eq_div,le_div_iff₀ ht]
  have ha : (‖a‖-‖b‖)^2 ≤ ‖a-b‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le a b) _
  by_cases he : 0 ≤ ‖a‖^2-‖b‖^2
  · rw [abs_of_nonneg he]
    nlinarith [sq_nonneg (t*‖a‖ - (‖a‖-‖b‖)),sq_nonneg (t*‖b‖ - (‖a‖-‖b‖)),
      sq_nonneg (t*‖a‖),sq_nonneg (t*‖b‖)]
  · rw [abs_of_neg (not_le.mp he)]
    nlinarith [sq_nonneg (t*‖a‖ + (‖a‖-‖b‖)),sq_nonneg (t*‖b‖ + (‖a‖-‖b‖)),
      sq_nonneg (t*‖a‖),sq_nonneg (t*‖b‖)]

end Mirror

end Kondo
