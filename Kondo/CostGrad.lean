module

public import Kondo.BendCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

variable {ω : Op V →ₗ[ℝ] ℝ}

omit [Fintype V] in
theorem debit_low {x : V → ℝ} (hx : smallField x) (f : V → ℝ) (ht : 0 < t) (i j : V) :
    -debit f x i j ≤ t + t⁻¹*(f i-f j)^2 := by
  rw [inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ ht,debit]
  nlinarith [sq_nonneg (f i-f j-t*(x i-x j)),mul_nonneg ht.le (sq_nonneg (f i-f j)),
    mul_le_mul_of_nonneg_left (hx.sq i j) (sq_nonneg t),sq_nonneg (f i-f j)]

theorem kernel_volume (hj : ∀ i j, J i j = J j i) (hd : 0 < d) :
    (∑ i, ∑ j, freeK J d i j) ≤ Fintype.card V / d := by
  rw [sum_comm]
  apply le_trans (sum_le_sum (s := univ) fun j _ => cutoff_col hj hd j)
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_left (by positivity) hd
  nlinarith [Real.pi_gt_three]

theorem gradient_value (hj : ∀ i j, J i j = J j i) (hd : 0 < d)
    (he : ∀ i, η i * η i = 1) (f : V → ℝ) (ht : 0 < t) :
    minEnergy (rkky (freeK J d) η) - value J η d f ≤
      t * (Fintype.card V/d) + t⁻¹ * (edges J f / (3*d^3)) := by
  obtain ⟨ω,hw,hm⟩ := minEnergy_exists (bentSpin (freeK J d) η f)
  unfold value
  rw [hm,debit_formula hw (DOS.kernel_symmetric hj d)]
  apply le_trans (sub_le_sub (minEnergy_le (rkky (freeK J d) η) hw) le_rfl)
  rw [sub_add_cancel_left]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (kernel_volume hj hd) ht.le)
    (mul_le_mul_of_nonneg_left (kernel_gradient hj hd f) (by positivity : 0 ≤ t⁻¹)))
  simp only [Finset.mul_sum,← sum_add_distrib,← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hb := mul_le_mul_of_nonneg_left (debit_low (small_signal he hw) f ht i j)
    (freeK_nn hj hd i j)
  linarith

end Mirror

end Kondo
