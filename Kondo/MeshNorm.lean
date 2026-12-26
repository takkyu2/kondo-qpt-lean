module

public import Kondo.Bare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {Ω D A B : Matrix I I ℝ}
  {f u v : I → ℝ} {s t r : ℝ}

omit [DecidableEq I] in
theorem at_le (f : I → ℝ) (i : I) : |f i| ≤ ‖f‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm _ _

theorem from_vec (hr : 0 ≤ r) (h : ∀ (f : I → ℝ) i, |(A *ᵥ f) i| ≤ r*‖f‖) :
    ‖A‖ ≤ r := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro f
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r*‖f‖)).mpr
  intro i
  exact (Real.norm_eq_abs _).le.trans (h f i)

theorem row_le (A : Matrix I I ℝ) (i : I) : (∑ j, |A i j|) ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  have e := Finset.le_sup (f := fun x => ∑ j, ‖A x j‖₊) (mem_univ i)
  simpa [NNReal.coe_sum,Real.norm_eq_abs] using (show
    ((∑ j, ‖A i j‖₊ : NNReal):ℝ) ≤ (↑(univ.sup fun x => ∑ j, ‖A x j‖₊) : ℝ) from e)

theorem from_rows (hr : 0 ≤ r) (h : ∀ i, (∑ j, |A i j|) ≤ r) : ‖A‖ ≤ r := by
  apply from_vec hr
  intro f i
  unfold Matrix.mulVec dotProduct
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (norm_nonneg f))
  rw [Finset.sum_mul]
  exact sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (at_le f j) (abs_nonneg _)

theorem product_norm (ha : ‖A‖ ≤ s) (hb : ‖B‖ ≤ t) : ‖A*B‖ ≤ s*t :=
  (Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem scale_norm (a : ℝ) (A : Matrix I I ℝ) : ‖a • A‖ = |a| * ‖A‖ := by
  rw [norm_smul,Real.norm_eq_abs]

end Mesh

end Kondo
