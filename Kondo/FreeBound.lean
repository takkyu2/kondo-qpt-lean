module

public import Kondo.Free

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {J : V → V → ℝ} {s : ℝ}

theorem gram_entry (A : Matrix V V ℂ) (j : V) :
    (Aᴴ * A) j j = ((∑ i, ‖A i j‖^2 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem free_iso (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    ((s^2 : ℝ) : ℂ) • ((freeR J s)ᴴ * freeR J s) +
      (hopping J * freeR J s)ᴴ * (hopping J * freeR J s) = 1 := by
  have he : (freeA J s * freeR J s)ᴴ * (freeA J s * freeR J s) = 1 := by
    rw [free_right h hs, conjTranspose_one, one_mul]
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc (freeA J s)ᴴ, norm_freeA h,
    add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm] at he
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc (hopping J)ᴴ]
  exact he

theorem free_full (h : ∀ i j, J i j = J j i) (hs : 0 < s) (j : V) :
    s^2 * (∑ i, ‖freeR J s i j‖^2) + ∑ i, ‖(hopping J * freeR J s) i j‖^2 = 1 := by
  have he := congrArg (fun A : Matrix V V ℂ => A j j) (free_iso h hs)
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gram_entry, one_apply_eq] at he
  exact_mod_cast he

theorem free_col (h : ∀ i j, J i j = J j i) (hs : 0 < s) (j : V) :
    (∑ i, ‖freeR J s i j‖^2) ≤ (s^2)⁻¹ := by
  rw [← one_div, le_div_iff₀ (by positivity)]
  have he := free_full h hs j
  have hn : 0 ≤ ∑ i, ‖(hopping J * freeR J s) i j‖^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  linarith

theorem free_point (h : ∀ i j, J i j = J j i) (hs : 0 < s) (i j : V) :
    ‖freeR J s i j‖^2 ≤ (s^2)⁻¹ :=
  (single_le_sum (f := fun k => ‖freeR J s k j‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (free_col h hs j)

theorem free_point_inv (h : ∀ i j, J i j = J j i) (hs : 0 < s) (i j : V) :
    ‖freeR J s i j‖ ≤ s⁻¹ := by
  have he := free_point h hs i j
  rw [← inv_pow] at he
  exact le_of_sq_le_sq he (by positivity)

theorem free_cont (h : ∀ i j, J i j = J j i) (hs : 0 < s) (i j : V) :
    ContinuousAt (fun t : ℝ => freeR J t i j) s := by
  have hi : ContinuousAt Ring.inverse (freeA J s).det := by
    rw [show (Ring.inverse : ℂ → ℂ) = fun z => z⁻¹ from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((free_unit h hs).ne_zero)
  have ha : Continuous (freeA J) := by unfold freeA; fun_prop
  have hc : ContinuousAt (freeR J) s :=
    (continuousAt_matrix_inv _ hi).comp ha.continuousAt
  exact (continuous_apply j).continuousAt.comp ((continuous_apply i).continuousAt.comp hc)

theorem remainder_eq (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    (hopping J * hopping J) * freeR J s =
      hopping J - (Complex.I * s) • (1 : Matrix V V ℂ) - ((s^2 : ℝ) : ℂ) • freeR J s := by
  have hm : hopping J * freeR J s = 1 - (Complex.I * s) • freeR J s := by
    have he := free_right h hs
    change ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) * freeR J s = 1 at he
    rw [add_mul, smul_mul_assoc, one_mul] at he
    exact eq_sub_of_add_eq' he
  rw [mul_assoc, hm, mul_sub, mul_one, mul_smul_comm, hm, smul_sub, smul_smul]
  rw [show (Complex.I * (s : ℂ)) * (Complex.I * s) = -((s^2 : ℝ) : ℂ) by
    push_cast
    linear_combination (s:ℂ)^2 * Complex.I_mul_I]
  rw [neg_smul]
  abel

theorem free_edge_tail (h : ∀ i j, J i j = J j i) (hs : 0 < s) {i j : V} (hij : i ≠ j) :
    |J i j| ≤ s^2 * ‖freeR J s i j‖ +
      (∑ k, ‖(hopping J * hopping J) i k‖) * s⁻¹ := by
  have he := congrArg (fun A : Matrix V V ℂ => A i j) (remainder_eq h hs)
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij,
    mul_zero, sub_zero] at he
  have hb : ‖((hopping J * hopping J) * freeR J s) i j‖ ≤
      (∑ k, ‖(hopping J * hopping J) i k‖) * s⁻¹ := by
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro k _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (free_point_inv h hs k j) (norm_nonneg _)
  have hh : |J i j| = ‖hopping J i j‖ := by simp [hopping]
  rw [hh, ← sub_add_cancel (hopping J i j) (((s^2 : ℝ) : ℂ) * freeR J s i j), ← he]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

end Kondo
