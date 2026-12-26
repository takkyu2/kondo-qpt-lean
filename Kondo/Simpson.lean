module

public import Kondo.Response

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V] {A B X : Op V}

theorem cube_short (ha : A*A = 0) (hb : B*B = 0) (hc : Commute A B) :
    (A+B) * ((A+B) * (A+B)) = 0 := by
  rw [add_mul A B (A+B), mul_add A, mul_add B, ha,hb, hc.symm.eq, zero_add, add_zero,
    mul_add,add_mul,← mul_assoc,ha,zero_mul,← mul_assoc B,hc.symm.eq,mul_assoc,hb]
  simp

theorem exp_quadratic (h : A * (A*A) = 0) (t : ℝ) :
    exp (t • A) = 1 + t • A + (t^2/2) • (A*A) := by
  simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [tsum_eq_sum (s := range 3)]
  · simp [sum_range_succ,Nat.factorial,smul_pow,smul_smul]
    rw [sq A]
    module
  · intro k hk
    have hk3 : 3 ≤ k := le_of_not_gt (mt mem_range.mpr hk)
    rw [pow_eq_zero_of_le hk3 (by rw [smul_pow,pow_succ A,sq,mul_assoc,h,smul_zero]), smul_zero]

theorem dress_quadratic (h : A * (A*A) = 0) (t : ℝ) (X : Op V) :
    dress (t • A) X =
      (1 - t • A + (t^2/2) • (A*A)) * X * (1 + t • A + (t^2/2) • (A*A)) := by
  rw [dress,← neg_smul,exp_quadratic h,exp_quadratic h,neg_sq,neg_smul,sub_eq_add_neg]

/-- The two-site similarity is quartic in the displacement. Its exact
difference uses only endpoint and midpoint commutators. -/
theorem simpson_cubic (h : A * (A*A) = 0) (X : Op V) :
    dress A X - X =
      (1/6:ℝ) • comm X A + (2/3:ℝ) • comm (dress ((1/2:ℝ) • A) X) A +
      (1/6:ℝ) • comm (dress A X) A := by
  have ht : dress A X =
      (1 - A + (1/2:ℝ) • (A*A)) * X * (1 + A + (1/2:ℝ) • (A*A)) := by
    simpa only [one_pow,one_smul] using dress_quadratic h 1 X
  have hh (Y : Op V) : A * (A * (A * Y)) = 0 := by
    rw [← mul_assoc A A Y,← mul_assoc,h,zero_mul]
  rw [ht,dress_quadratic h]
  simp only [comm, sub_mul, add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm,
    mul_one,one_mul,mul_assoc,h,hh,mul_zero,smul_zero]
  module

end Kondo
