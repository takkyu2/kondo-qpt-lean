module

public import Kondo.Spread

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped ComplexConjugate Matrix

namespace Kondo

variable {V : Type} [Fintype V] {J : V → V → ℝ} {s d z : ℝ}

def cayley (J : V → V → ℝ) (s : ℝ) : Matrix V V ℂ :=
  (freeA J s)ᴴ * freeR J s

theorem free_normal (h : ∀ i j, J i j = J j i) (s : ℝ) :
    freeA J s * (freeA J s)ᴴ = (freeA J s)ᴴ * freeA J s := by
  rw [freeA_adj h]
  change ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J) * _ =
    _ * ((Complex.I * s) • (1 : Matrix V V ℂ) + hopping J)
  simp only [add_mul, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
    smul_add, smul_smul, neg_mul, mul_neg]
  abel

theorem cayley_iso (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    (cayley J s)ᴴ * cayley J s = 1 := by
  unfold cayley
  rw [conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc, ← mul_assoc (freeA J s),
    free_normal h, mul_assoc (freeA J s)ᴴ, free_right h hs, mul_one,
    ← conjTranspose_mul, free_right h hs, conjTranspose_one]

theorem cayley_eq (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    cayley J s = 1 - (2 * (Complex.I * (s : ℂ))) • freeR J s := by
  have he : (freeA J s)ᴴ = freeA J s - (2 * (Complex.I * (s : ℂ))) • 1 := by
    rw [freeA_adj h]
    change _ = (Complex.I * s) • (1 : Matrix V V ℂ) + hopping J - _
    rw [two_mul, add_smul, neg_smul]
    abel
  rw [cayley, he, sub_mul, smul_mul_assoc, one_mul, free_right h hs]

theorem cayley_form (h : ∀ i j, J i j = J j i) (hs : 0 < s) :
    hopping J * (cayley J s * hopping J) =
    hopping J * hopping J - (2 * (Complex.I * (s : ℂ))) •
      (hopping J - (Complex.I * s) • 1 - ((s^2 : ℝ) : ℂ) • freeR J s) := by
  have hcomm : freeR J s * hopping J = hopping J * freeR J s := by
    have he : hopping J = freeA J s - (Complex.I * (s : ℂ)) • 1 := by
      unfold freeA hopping
      abel
    rw [he, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one,
      free_left h hs, free_right h hs]
  rw [cayley_eq h hs, sub_mul, one_mul, smul_mul_assoc, hcomm, mul_sub, mul_smul_comm,
    ← mul_assoc (hopping J), remainder_eq h hs]

theorem cayley_sandwich (h : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hr : ∀ i, (∑ k, (J i k)^2) ≤ z) (i j : V) :
    ‖(hopping J * (cayley J s * hopping J)) i j‖ ≤ z := by
  let B := cayley J s * hopping J
  have hc : Bᴴ * B = (hopping J)ᴴ * hopping J := by
    unfold B
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (cayley J s)ᴴ, cayley_iso h hs, one_mul]
  have hd := congrArg (fun A : Matrix V V ℂ => A j j) hc
  simp only [gram_entry, hopping, of_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_inj] at hd
  have hu : (∑ k, ‖B k j‖^2) ≤ z := by
    rw [hd]
    simpa only [h j] using hr j
  have hx : (∑ k, ‖hopping J i k‖^2) ≤ z := by simpa [hopping] using hr i
  have hz := (sum_nonneg fun k _ => sq_nonneg _).trans hu
  apply le_of_sq_le_sq _ hz
  change ‖(hopping J * B) i j‖ ^ 2 ≤ z ^ 2
  rw [Matrix.mul_apply]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp_rw [norm_mul]
  apply (sum_mul_sq_le_sq_mul_sq _ _ _).trans
  rw [sq z]
  exact mul_le_mul hx hu (by positivity) hz

theorem sharp_edge (h : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hr : ∀ i, (∑ k, (J i k)^2) ≤ z) {i j : V} (hij : i ≠ j) :
    |J i j| ≤ s^2 * ‖freeR J s i j‖ + z/(2*s) := by
  have he := (Complex.abs_im_le_norm _).trans (cayley_sandwich h hs hr i j)
  have hreal : ((hopping J * hopping J) i j).im = 0 := by
    simp [Matrix.mul_apply, hopping, Complex.im_sum, Complex.mul_im]
  unfold hopping at hreal
  rw [cayley_form h hs] at he
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hij, mul_zero,
    sub_zero, Complex.sub_im, hreal, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
    hopping, of_apply, zero_mul, add_zero, zero_add, one_mul, sub_zero, zero_sub, abs_neg,
    abs_mul, abs_of_pos hs, abs_of_pos (show (0:ℝ)<2 by norm_num)] at he
  have hh : |J i j - s^2*(freeR J s i j).re| ≤ z/(2*s) := (le_div_iff₀ (by positivity : 0 < 2*s)).mpr (by rw [mul_comm]; exact he)
  have ha := abs_sub_abs_le_abs_sub (J i j) (s^2 * (freeR J s i j).re)
  rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at ha
  linarith [mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm (freeR J s i j)) (sq_nonneg s)]

end Kondo
