module

public import Kondo.RadialIntegral
public import Kondo.RadialBeta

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

theorem rate_tail (hh : 1/20000 ≤ h) (hm : 400000000000 ≤ m) :
    rate h^m ≤ 1/100 := by
  have hw := rate_pos h
  have he : 1 + h^2/9 = (rate h)⁻¹ := by unfold rate; field_simp
  have ht := one_add_mul_le_pow (show -2 ≤ h^2/9 by nlinarith) m
  rw [he,inv_pow] at ht
  have hm' : (400000000000:ℝ) ≤ m := by exact_mod_cast hm
  have hb : (100:ℝ) ≤ 1+m*(h^2/9) := by
    have ha : (1/20000:ℝ)^2 ≤ h^2 := pow_le_pow_left₀ (by norm_num) hh 2
    nlinarith only [mul_le_mul hm' ha (by norm_num) (by positivity)]
  rw [← inv_eq_one_div]
  exact (le_inv_comm₀ (by positivity) (by norm_num)).mpr (hb.trans ht)

theorem sum_beta (hh : 1/20000 ≤ h) (hm : 400000000000 ≤ m) :
    2.98 ≤ h * ∑ i ∈ range m, wall i * rate h^i := by
  let S := ∑ i ∈ range m, wall i * rate h^i
  have hr := rate_pos h
  have hs : 0 ≤ S := sum_nonneg fun i _ => mul_nonneg (wall_pos i).le (by positivity)
  have he := mul_le_mul_of_nonneg_right (beta_square hr.le m) (sub_nonneg.mpr (rate_le h))
  rw [geom_sum_mul_neg] at he
  have hx : 1-rate h ≤ h^2/9 := by
    rw [rate]
    field_simp
    nlinarith [sq_nonneg (h^2)]
  have hy : 1-rate h^m ≤ S^2*(h^2/9) := he.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg S))
  change 2.98 ≤ h*S
  nlinarith only [hy,rate_tail hh hm,mul_nonneg (by linarith : 0 ≤ h) hs]

end Radial

end Kondo
