module

public import Kondo.RadialValues
public import Kondo.RadialRise

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h : ℝ}

theorem beta_prefix (h : ℝ) :
    (∑ n ∈ range 6, wall n * rate h^n) ≤ 2.71 := by
  calc
    _ ≤ ∑ n ∈ range 6, wall n :=
      sum_le_sum fun i _ => mul_le_of_le_one_right (wall_pos i).le
        (pow_le_one₀ (rate_pos h).le (rate_le h))
    _ ≤ _ := by norm_num [sum_range_succ,wall_succ,wall_zero]

theorem spread_step (hv : n+1 < N) (hw : 161 < N) (hn : 5 ≤ n) (h : ℝ) :
    2.46*(wall (n+1)*rate h^(n+1)) ≤ coeff h n*((3/2)*mom N (n+1)) := by
  have hl := val_bound (by omega : 6 ≤ n+1) hv hw
  push_cast at hl
  have hs := mul_le_mul_of_nonneg_right hl (mul_nonneg (wall_pos (n+1)).le
    (pow_nonneg (rate_pos h).le n))
  have hp := mul_le_of_le_one_right (mul_nonneg (wall_pos (n+1)).le
    (pow_nonneg (rate_pos h).le n)) (rate_le h)
  rw [coeff,pow_succ]
  linarith only [hs,hp]

theorem spread_sum (hv : m < N) (hw : 161 < N) (hm : 5 ≤ m) (h : ℝ) :
    2.46*((∑ n ∈ range (m+1), wall n * rate h^n)-2.71) ≤ spreadFee N m h := by
  let f (n : ℕ) := coeff h n*((3/2)*mom N (n+1))
  have he : 0 ≤ ∑ i ∈ range 5, f i := sum_nonneg fun i _ =>
    mul_nonneg (coeff_pos h _).le (mul_nonneg (by norm_num) (mom_nn N _))
  have ht : 2.46*(∑ i ∈ range (m-5), wall (6+i)*rate h^(6+i)) ≤
      ∑ i ∈ range (m-5), f (5+i) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mem_range] at hi
    rw [show 6+i=5+i+1 by omega]
    exact spread_step (by omega : 5+i+1 < N) hw (by omega) h
  change _ ≤ ∑ i ∈ range m, f i
  conv_rhs => rw [show m=5+(m-5) by omega,sum_range_add]
  rw [show m+1=6+(m-5) by omega,sum_range_add]
  linarith only [he,ht,beta_prefix h]

theorem spread_bound (hv : m < N) (hw : 161 < N)
    (hm : 400000000000 ≤ m) (hh : 1/20000 ≤ h) :
    2.46*(2.98-2.71*h) ≤ h*spreadFee N m h := by
  have ht := mul_le_mul_of_nonneg_left (spread_sum hv hw (by omega) h) (by linarith : 0 ≤ h)
  linarith only [ht,sum_beta hh (by omega : 400000000000 ≤ m+1)]

end Radial

end Kondo
