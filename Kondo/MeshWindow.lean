module

public import Kondo.MeshFermi

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem strip_bound (ht : 0 < T) {v : ℝ} (hv : 0 ≤ v) (hl : v ≤ 1/T) (e : ℝ) :
    Real.exp (v*e)*fermi T e ≤ 1 := by
  rw [fermi,ite_eq_right ht.ne',← div_eq_mul_inv,div_le_one (by positivity)]
  rcases le_total e 0 with h|h
  · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hv h)).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1))
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right hl h).trans_eq (by ring)

theorem line_abs (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T) (e : ℝ)
    (i j : Fin n) : |line n dt T e i j| ≤ dt := by
  have hi (i : Fin n) : (i.val:ℝ)*dt ≤ 1/T := by
    rw [← hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hd.le
  simp only [line,of_apply,abs_mul,abs_of_pos hd,abs_of_pos (Real.exp_pos _),mul_assoc]
  apply mul_le_of_le_one_right hd.le
  split
  next h =>
    rw [abs_of_nonneg (f_pos _ _),← neg_mul_neg ((j.val:ℝ)*dt-i.val*dt) e,neg_sub]
    exact strip_bound ht (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast h.le) hd.le)) ((sub_le_self _ (by positivity)).trans (hi i)) _
  next h =>
    rw [abs_neg,abs_of_nonneg (f_pos _ _)]
    exact strip_bound ht (sub_nonneg.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast not_lt.mp h) hd.le)) ((sub_le_self _ (by positivity)).trans (hi j)) _

end Mesh

end Kondo
