module

public import Kondo.ReturnDecay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem inverse_drop (hx : 1 < x) :
    1/(x*√x) ≤ 2*(1/√(x-1) - 1/√x) := by
  have hu : 0 < x-1 := sub_pos.mpr hx
  have hv : 0 < x := by linarith
  have h := Real.sq_sqrt hu.le
  have g := Real.sq_sqrt hv.le
  have hc : √(x-1) ≤ √x := Real.sqrt_le_sqrt (by linarith)
  have ht : √(x-1)*(√x+√(x-1)) ≤ 2*x := by
    nlinarith only [h,g,mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < √x+√(x-1) by positivity)
  nlinarith only [ht,congrArg (fun b : ℝ => 2*x*b) h,congrArg (fun b : ℝ => 2*x*b) g]

def drop (n : ℕ) := (5/6:ℝ)*(1/√((n:ℝ)-1))

theorem decay (hn : 1 < n) :
    √((back n - back (n+1))*(back n + back (n+1))) ≤ √2 * (drop n - drop (n+1)) := by
  have hx : (1:ℝ) < n := by exact_mod_cast hn
  have ht : back n + back (n+1) ≤ 2*((5/12:ℝ)/n) := by
    have h := back_upper (by omega : 1 ≤ n+1)
    push_cast at h
    linarith [back_upper hn.le,h.trans (div_le_div_of_nonneg_left (by norm_num)
      (by positivity) (show (n:ℝ) ≤ n+1 by linarith))]
  have hs := mul_le_mul (difference hn.le) ht (add_nonneg (back_nn _) (back_nn _)) (by positivity)
  apply le_trans (Real.sqrt_le_sqrt hs)
  have he : √((5/12:ℝ)/(n:ℝ)^2 * (2*((5/12:ℝ)/n))) =
      √2*((5/12:ℝ)*(1/(n*√n))) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    rw [mul_pow,Real.sq_sqrt (by norm_num),mul_pow,div_pow 1,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [he,drop,drop,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  linarith only [inverse_drop hx]

end Trinomial

end Kondo
