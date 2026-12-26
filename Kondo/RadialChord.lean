module

public import Kondo.RadialDigits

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


variable {t z y : ℝ}

theorem trapezoid (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) :
    2*t*(1-t^n) ≤ n*(1-t)*(1+t^n) := by
  have hi (i : ℕ) (h : i ∈ range n) : t*(t^i+t^(n-1-i)) ≤ 1+t^n := by
    rw [mem_range] at h
    have hh := mul_nonneg (sub_nonneg.mpr (pow_le_one₀ ht hu (n := i)))
      (sub_nonneg.mpr (pow_le_one₀ ht hu (n := n-1-i)))
    have hx : t*(t^i*t^(n-1-i)) = t^n := by
      rw [← pow_add,← pow_succ',show i+(n-1-i)+1=n by omega]
    linarith only [mul_le_mul_of_nonneg_left hh ht,hx,hu]
  have he := sum_le_sum hi
  rw [← Finset.mul_sum,sum_add_distrib,sum_range_reflect (fun i => t^i) n,
    sum_const,card_range,nsmul_eq_mul] at he
  have hh := mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hu)
  rw [← geom_sum_mul_neg]
  linarith only [hh]

theorem chord (hz : 0 ≤ z) : 4*13520*z ≤ 152*(1+13520*z^2)^2 := by
  have h1 := sq_nonneg (z-0.00495)
  have h2 := sq_nonneg (z^2-0.00495^2)
  linarith only [h1,h2,hz]

theorem double_chord (hz : 0 ≤ z) (hl : z ≤ 1/152) (_hy : 0 ≤ y)
    (ht : 1-y ≤ 13520*z^2*(1+y)) :
    1-y^2 ≤ 152*z := by
  have ha : 1-13520*z^2 ≤ (1+13520*z^2)*y := by linarith
  have hh := pow_le_pow_left₀ (by nlinarith : 0 ≤ 1-13520*z^2) ha 2
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (1+13520*z^2)^2)
  linarith only [hh,mul_le_mul_of_nonneg_right (chord hz) hz]

theorem chord_bound (ht : 0 ≤ t) (hu : t ≤ 1) (hz : 0 ≤ z) (hx : 1-t=z^2) :
    1-t^54000 ≤ 152*z := by
  by_cases hl : z ≤ 1/152
  · rw [show 54000=27000*2 by decide,pow_mul]
    have hi := trapezoid ht hu 27000
    rw [hx,show ((27000:ℕ):ℝ)=27000 by norm_num] at hi
    have hs : 1.998 ≤ 2*t := by nlinarith
    apply double_chord hz hl (pow_nonneg ht _)
    linarith only [hi,mul_le_mul_of_nonneg_right hs
      (sub_nonneg.mpr (pow_le_one₀ ht hu (n := 27000))),
      show 0 ≤ z^2*(1+t^27000) by positivity]
  linarith only [hl,pow_nonneg ht 54000]

end Radial

end Kondo
