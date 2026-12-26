module

public import Kondo.MeshRepresent
public import Kondo.CeilParameters

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

open Gas
variable {I : Type} [Fintype I] [DecidableEq I] {A C : Matrix I I ℝ}
  {s dt β : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem scaled (hd : 0 < dt) (C A : Matrix I I ℝ) (i j : I) :
    dt * guardH (raw dt C) (raw dt A) i j = |(C-A) i j| + |(C-A) j i| := by
  simp only [guardH,of_apply,Pi.sub_apply,raw,← sub_div,abs_div,abs_of_pos hd,Matrix.sub_apply]
  field_simp

omit [Fintype I] [DecidableEq I] in
theorem scaled_sum (hd : 0 < dt) (C A : Matrix I I ℝ) (i : I) (S : Finset I) :
    dt * ∑ j ∈ S, guardH (raw dt C) (raw dt A) i j =
      (∑ j ∈ S, |(C-A) i j|) + ∑ j ∈ S, |(C-A) j i| := by
  simp only [Finset.mul_sum,scaled hd,Finset.sum_add_distrib]

theorem high_bound (hd : 0 < dt) (hs : 0 < s) (h : schur (C-A) ≤ 336/s) (i : I) :
    s * (dt * ∑ j, guardH (raw dt C) (raw dt A) i j) ≤ 8192 := by
  rw [scaled_sum hd]
  apply le_trans (mul_le_mul_of_nonneg_left
    (add_le_add ((schur_row _ _).trans h) ((schur_col _ _).trans h)) hs.le)
  field_simp
  norm_num

omit [DecidableEq I] in
theorem high_l2 (hd : 0 < dt) (h : Rows (C-A) (4*(16*dt)) ∧ Rows (C-A)ᵀ (4*(16*dt))) (i : I) :
    dt * (∑ j, guardH (raw dt C) (raw dt A) i j ^ 2) ≤ 8192 := by
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc,← sq]
  simp only [Finset.mul_sum,← mul_pow,scaled hd]
  have hx : ∀ x y : ℝ, (|x|+|y|)^2 ≤ 2*x^2 + 2*y^2 := by
    intro x y
    have hu := sq_nonneg (|x|-|y|)
    rw [sub_sq,sq_abs,sq_abs] at hu
    rw [add_sq,sq_abs,sq_abs]
    linarith only [hu]
  refine le_trans (sum_le_sum fun j _ => hx _ _) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  have hc := h.2 i
  simp only [transpose_apply] at hc
  linarith only [hd,h.1 i,hc]

end Mesh

end Kondo
