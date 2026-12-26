module

public import Kondo.MomentLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {g u d s m k b T : ℝ} {A : Op V} {ω : Op V →ₗ[ℝ] ℝ}

theorem patch_cap (r : V → ℝ) (j : V) :
    Bound (patchCol r j) (len (fun i => (r i : ℂ))) := by
  refine ⟨len_pos _,fun x => ?_⟩
  have he : patchCol r j *ᵥ x = x j • fun i => (r i : ℂ) := by
    funext i
    simp [patchCol,mulVec,dotProduct,mul_comm]
  have hx : ‖x j‖ ≤ len x := by
    apply le_of_sq_le_sq _ (len_pos _)
    rw [len_sq]
    exact single_le_sum (f := fun i => ‖x i‖^2) (fun _ _ => sq_nonneg _) (mem_univ j)
  rw [he,len_smul,mul_comm]
  exact mul_le_mul_of_nonneg_left hx (len_pos _)

theorem layer_bound {D : Matrix V V ℂ} (hj : ∀ i j, J i j = J j i)
    (s : ℝ) (hd : Bound D b) (i l : V) :
    ‖(freeR J s * D * freeR J s) i l‖ ≤ b*(qSq J i s + qSq J l s)/2 := by
  rw [mul_assoc]
  refine (bilinear _ _ _ _).trans ?_
  rw [free_trans hj,qSq_len,qSq_len]
  refine (mul_le_mul_of_nonneg_left (hd.col _ _) (len_pos _)).trans ?_
  nlinarith [mul_nonneg hd.1 (sq_nonneg (len ((freeR J s).col i) - len ((freeR J s).col l)))]

namespace Levels

variable (L : Levels A) (w : Weights (Config V))

theorem line_layer (ho : Function.Injective o) (j : V) (t : Bool)
    (hb : 0 ≤ b) (hf : ∀ y, |fixedPart (L.avg w) g u j t y| ≤ b) :
    Bound ((L.cols w (localLine o j t))ᴴ * L.cols w (sources o g u t))
      (b + patchNorm (L.avg w) o g j t) := by
  rw [L.vertex_split w ho]
  apply Bound.add _ (patch_cap _ _)
  exact bound_pointwise hb (fun y => by rw [Complex.norm_real,Real.norm_eq_abs]; exact hf y)

theorem off_remainder (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    {U : V → Op V} {W : Matrix (Config V × Config V) V ℂ}
    (hu : Bound (L.cols w U) k) (hw : Bound W m) (i l : V) :
    ‖(freeR J s * (L.cols w U)ᴴ * L.R s * W * freeR J s) i l‖ ≤
      k*m*((qSq J i s/s + qSq J l s/s)/2) := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc]
  apply (bilinear _ _ _ _).trans
  rw [Matrix.transpose_mul,L.cols_real,free_trans hj,← Matrix.mul_assoc]
  apply (mul_le_mul (hu.col _ _) (((L.res_norm hs).mul hw).col _ _)
    (len_pos _) (mul_nonneg hu.1 (len_pos _))).trans
  rw [qSq_len,qSq_len]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hu.1 hw.1)
    (sq_nonneg (len ((freeR J s).col i) - len ((freeR J s).col l)))]

end Levels

end Kondo
