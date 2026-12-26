module

public import Kondo.BDiag
public import Kondo.CutLow
public import Kondo.Ensemble

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Levels

variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℝ}
  (L : Levels A) {V : Type} (w : Weights I)

variable [Fintype V] {J : V → V → ℝ} {s : ℝ}
  {X W : Matrix (I × I) V ℂ} {m k : ℝ}

theorem res_norm (hs : 0 < s) : Bound (L.R s) s⁻¹ := by
  refine bound_pointwise (a := fun t => (poleDen s (L.freq t))⁻¹) (inv_nonneg.mpr hs.le) ?_
  intro t
  apply le_of_sq_le_sq _ (by positivity)
  rw [pole_sq,inv_pow]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))

theorem one_leg (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (hx : L.gen * X = -(X * hopping J) + W) (ha : Bound X m) (hw : Bound W k) (i : V) :
    s * len ((L.R s * X).col i) ≤ (s*m+k) * len ((freeR J s).col i) := by
  rw [L.resolvent_X hj hs hx,col_add]
  apply le_trans (mul_le_mul_of_nonneg_left ((len_add _ _).trans
    (add_le_add (ha.col _ _) (((L.res_norm hs).mul hw).col _ _))) hs.le)
  exact le_of_eq (by field_simp)

omit [Fintype V] in
theorem cols_real (U : V → Matrix I I ℝ) : ((L.cols w U)ᴴ)ᵀ = L.cols w U := by
  ext i j
  simp [cols_apply]

theorem remainder (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    {U : V → Matrix I I ℝ} (hu : Bound (L.cols w U) m) (hw : Bound W k) (i : V) :
    ‖(freeR J s * (L.cols w U)ᴴ * L.R s * W * freeR J s) i i‖ ≤
      (m*k/s) * len ((freeR J s).col i)^2 := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  apply (bilinear _ _ _ _).trans
  rw [Matrix.transpose_mul,L.cols_real,free_trans hj,← Matrix.mul_assoc]
  apply (mul_le_mul (hu.col _ _) (((L.res_norm hs).mul hw).col _ _)
    (len_pos _) (mul_nonneg hu.1 (len_pos _))).trans_eq
  ring

end Levels

end Kondo
