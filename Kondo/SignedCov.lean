module

public import Kondo.MirrorK

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

variable {J' : V → V → ℝ} {σ : V → ℝ} (p : Equiv.Perm V)

theorem cov_coeff (hσ : ∀ i, σ i * σ i = 1)
    (hc : ∀ i j, J' (p i) (p j) = J i j * (σ i * σ j)) (s : ℝ) :
    (freeA J' s).submatrix p p = colorD σ * freeA J s * colorD σ := by
  ext i j
  simp only [freeA,submatrix_apply,Matrix.add_apply,Matrix.smul_apply,of_apply,
    colorD,diagonal_mul,mul_diagonal,Matrix.one_apply,Equiv.apply_eq_iff_eq,hc,smul_eq_mul]
  have hh : (σ i : ℂ)*(σ i : ℂ) = 1 := by exact_mod_cast hσ i
  by_cases h : i = j
  · subst j
    simp only [ite_true]
    push_cast
    linear_combination -(Complex.I * (s:ℂ)) * hh
  simp only [h,ite_false]
  push_cast
  ring

theorem cov_pole (hj : ∀ i j, J i j = J j i) (hj' : ∀ i j, J' i j = J' j i)
    (hσ : ∀ i, σ i * σ i = 1)
    (hc : ∀ i j, J' (p i) (p j) = J i j * (σ i * σ j)) (hs : 0 < s) :
    (freeR J' s).submatrix p p = colorD σ * freeR J s * colorD σ := by
  have hi : (1 : Matrix V V ℂ).submatrix p p = 1 := by
    ext i j
    simp [Matrix.one_apply]
  have hl : (freeR J' s).submatrix p p * (freeA J' s).submatrix p p = 1 := by
    rw [submatrix_mul_equiv,free_left hj' hs, hi]
  have hr : (freeA J' s).submatrix p p * (colorD σ * freeR J s * colorD σ) = 1 := by
    rw [cov_coeff p hσ hc,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ (colorD σ) (colorD σ),
      color_sq hσ,mul_one,Matrix.mul_assoc _ (freeA J s),free_right hj hs,mul_one,color_sq hσ]
  exact left_inv_eq_right_inv hl hr

theorem cov_kernel (hj : ∀ i j, J i j = J j i) (hj' : ∀ i j, J' i j = J' j i)
    (hσ : ∀ i, σ i * σ i = 1)
    (hc : ∀ i j, J' (p i) (p j) = J i j * (σ i * σ j)) (hd : 0 < d) (i j : V) :
    freeK J' d (p i) (p j) = freeK J d i j := by
  have hn (x : V) : ‖(σ x : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,pow_two,hσ]
  have ht (t : ℝ) (ht : 0 < t) : freeTail J' t (p i) (p j) = freeTail J t i j := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s hs
    have he := congrArg (fun B : Matrix V V ℂ => B i j)
      (cov_pole p hj hj' hσ hc (ht.trans hs))
    simp only [submatrix_apply,colorD,mul_diagonal,diagonal_mul] at he
    simp only [he,norm_mul,mul_pow,hn,one_mul,mul_one]
  rw [freeK,freeK,ht d hd,ht _ (by positivity)]

end Mirror

end Kondo
