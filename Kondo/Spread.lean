module

public import Kondo.Color

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped ComplexConjugate Matrix

namespace Kondo

variable {V : Type} [Fintype V] {J : V → V → ℝ} {s d z : ℝ}

theorem free_energy (h : ∀ i j, J i j = J j i) (s : ℝ)
    (B : Matrix V V ℂ) (j : V) :
    s^2 * (∑ i, ‖B i j‖^2) + ∑ i, ‖(hopping J * B) i j‖^2 =
    ∑ i, ‖(freeA J s * B) i j‖^2 := by
  have he : (freeA J s * B)ᴴ * (freeA J s * B) =
      ((s^2 : ℝ) : ℂ) • (Bᴴ * B) + (hopping J * B)ᴴ * (hopping J * B) := by
    rw [conjTranspose_mul, mul_assoc, ← mul_assoc (freeA J s)ᴴ, norm_freeA h,
      add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm, conjTranspose_mul,
      mul_assoc, ← mul_assoc (hopping J)ᴴ]
    simp only [mul_assoc]
  have hb := congrArg (fun A : Matrix V V ℂ => A j j) he.symm
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gram_entry] at hb
  exact_mod_cast hb

theorem schur_row (A B : Matrix V V ℂ) (i j : V) :
    ‖(A * B) i j‖^2 ≤ (∑ k, ‖A i k‖) * ∑ k, ‖A i k‖ * ‖B k j‖^2 := by
  have hh := sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => Real.sqrt ‖A i k‖)
    (fun k => Real.sqrt ‖A i k‖ * ‖B k j‖)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (norm_nonneg _)] at hh
  rw [Matrix.mul_apply]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) ?_
  simpa only [norm_mul] using hh

theorem schur_col (A B : Matrix V V ℂ) (j : V)
    (hr : ∀ i, (∑ k, ‖A i k‖) ≤ z) (hc : ∀ k, (∑ i, ‖A i k‖) ≤ z) :
    ∑ i, ‖(A * B) i j‖^2 ≤ z^2 * ∑ k, ‖B k j‖^2 := by
  have hz : 0 ≤ z := (sum_nonneg fun k _ => norm_nonneg _).trans (hr j)
  apply le_trans (b := ∑ i, z * ∑ k, ‖A i k‖ * ‖B k j‖^2)
  · exact sum_le_sum fun i _ => (schur_row A B i j).trans
      (mul_le_mul_of_nonneg_right (hr i) (by positivity))
  rw [← Finset.mul_sum, sum_comm, sq, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hz
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hc k) (sq_nonneg _)

theorem coord_comm (J : V → V → ℝ) (s : ℝ) (f : V → ℝ) (i k : V) :
    (freeA J s * colorD f - colorD f * freeA J s) i k =
    (J i k : ℂ) * ((f k : ℂ) - f i) := by
  simp only [freeA, colorD, Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply]
  split
  · subst k; ring
  · ring

theorem coord_bound (J : V → V → ℝ) (s : ℝ) (f : V → ℝ)
    (hf : ∀ i k, J i k ≠ 0 → |f k - f i| ≤ 1) (i k : V) :
    ‖(freeA J s * colorD f - colorD f * freeA J s) i k‖ ≤ |J i k| := by
  rw [coord_comm, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases he : J i k = 0
  · simp [he]
  · exact mul_le_of_le_one_right (abs_nonneg _) (hf _ _ he)

theorem free_spread (h : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hr : ∀ i, (∑ k, |J i k|) ≤ z) (j : V) (f : V → ℝ)
    (hf : ∀ i k, J i k ≠ 0 → |f k - f i| ≤ 1) (hj : f j = 0) :
    (∑ i, (f i)^2 * ‖freeR J s i j‖^2) ≤ z^2 * (s^4)⁻¹ := by
  let A := freeA J s * colorD f - colorD f * freeA J s
  have hb (i k : V) : ‖A i k‖ ≤ |J i k| := coord_bound J s f hf i k
  have hsch := schur_col A (freeR J s) j
    (fun i => (sum_le_sum fun k _ => hb i k).trans (hr i))
    (fun k => (sum_le_sum fun i _ => (hb i k).trans_eq (congrArg abs (h i k))).trans (hr k))
  have he : ∀ i, (A * freeR J s) i j = (freeA J s * (colorD f * freeR J s)) i j := by
    intro i
    simp only [A, sub_mul, mul_assoc, free_right h hs, mul_one, Matrix.sub_apply]
    by_cases hij : i = j <;> simp [colorD, hij, hj]
  simp_rw [he] at hsch
  have ha := free_energy h s (colorD f * freeR J s) j
  have hn : 0 ≤ ∑ i, ‖(hopping J * (colorD f * freeR J s)) i j‖^2 := by positivity
  have hfin := hsch.trans (mul_le_mul_of_nonneg_left (free_col h hs j) (sq_nonneg _))
  have hx : s^2 * (∑ i, ‖(colorD f * freeR J s) i j‖^2) ≤ z^2 * (s^2)⁻¹ := by linarith
  simp only [colorD, diagonal_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hx
  apply le_of_mul_le_mul_left _ (by positivity : 0 < s^2)
  exact hx.trans_eq (by field_simp)

theorem tail_spread (h : ∀ i j, J i j = J j i) (hd : 0 < d)
    (hr : ∀ i, (∑ k, |J i k|) ≤ z) (j : V) (f : V → ℝ)
    (hf : ∀ i k, J i k ≠ 0 → |f k - f i| ≤ 1) (hj : f j = 0) :
    (∑ i, (f i)^2 * freeTail J d i j) ≤ z^2/(3*d^3) := by
  have hm (i : V) (_ : i ∈ Finset.univ) :=
    (tail_integrable h hd i j).const_mul ((f i)^2)
  have ht := (integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hd).const_mul (z^2)
  unfold freeTail
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ hm]
  apply le_trans (setIntegral_mono_on (integrable_finsetSum _ hm) ht
    measurableSet_Ioi (fun s hs => ?_))
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hd]
    norm_num [Real.rpow_neg hd.le]
    exact le_of_eq (by field_simp)
  · have h0 : 0 < s := hd.trans hs
    rw [Real.rpow_neg h0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact free_spread h h0 hr j f hf hj

/-- Volume-uniform second moment for every real 1-Lipschitz position observable. -/
theorem cutoff_spread (h : ∀ i j, J i j = J j i) (hd : 0 < d)
    (hr : ∀ i, (∑ k, |J i k|) ≤ z) (j : V) (f : V → ℝ)
    (hf : ∀ i k, J i k ≠ 0 → |f k - f i| ≤ 1) (hj : f j = 0) :
    (∑ i, (f i)^2 * freeK J d i j) ≤ z^2/(3*Real.pi*d^3) := by
  have hh (i : V) : (f i)^2 * freeK J d i j ≤
      ((f i)^2 * freeTail J d i j) / Real.pi := by
    rw [mul_div_assoc, freeK]
    simp only [Nat.cast_ofNat]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [div_le_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [mul_nonneg Real.pi_pos.le (tail_nonneg J (2*d) i j)]
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [← Finset.sum_div]
  apply (div_le_div_of_nonneg_right (tail_spread h hd hr j f hf hj) Real.pi_pos.le).trans
  exact le_of_eq (by field_simp)

end Kondo
