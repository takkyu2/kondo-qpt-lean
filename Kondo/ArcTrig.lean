module

public import Kondo.PhaseInv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Real

variable {d x : ℝ}

theorem turn_bounds : 2093/1000 ≤ 2*π/3 ∧ 2*π/3 ≤ 2095/1000 := by
  constructor <;> linarith [pi_gt_three,Real.pi_gt_d4,Real.pi_lt_d4]

theorem turn_sine (hd : 0 ≤ d) :
    3.62*d-2.66*d^3 ≤ √3 * sin (2*π/3*d) := by
  have h1 : (1.732:ℝ) ≤ √3 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have h2 : √3 ≤ 1.733 := by rw [sqrt_le_iff]; norm_num
  have hh := mul_le_mul_of_nonneg_left
    (sin_ge_sub_cube (show 0 ≤ 2*π/3*d by positivity)) (sqrt_nonneg 3)
  have hp := mul_le_mul h1 turn_bounds.1 (by norm_num) (sqrt_nonneg _)
  have hq := mul_le_mul h2 (pow_le_pow_left₀ (by positivity) turn_bounds.2 3)
    (by positivity) (by norm_num)
  linarith only [hh,mul_le_mul_of_nonneg_right hp hd,
    mul_le_mul_of_nonneg_right hq (pow_nonneg hd 3),hd,pow_nonneg hd 3]

theorem turn_cos (d : ℝ) :
    -2.2*d^2 ≤ cos (2*π/3*d) - 1 := by
  have hh := pow_le_pow_left₀ (by positivity) turn_bounds.2 2
  have hc : 1 - (2*π/3*d)^2 / 2 ≤ cos (2*π/3*d) := one_sub_sq_div_two_le_cos
  linarith only [hc,mul_le_mul_of_nonneg_right hh (sq_nonneg d),sq_nonneg d]

theorem turn_center : cos (2*π/3) = -(1/2) ∧ sin (2*π/3) = √3/2 := by
  rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,sin_pi_sub,cos_pi_div_three,sin_pi_div_three]
  exact ⟨rfl,rfl⟩

theorem turn_minus (d : ℝ) :
    1 + 2*cos (2*π/3*(1-d)) = 1-cos (2*π/3*d) + √3*sin (2*π/3*d) := by
  rw [mul_sub,mul_one,cos_sub,turn_center.1,turn_center.2]
  ring

theorem turn_plus (d : ℝ) :
    -(1 + 2*cos (2*π/3*(1+d))) = cos (2*π/3*d)-1 + √3*sin (2*π/3*d) := by
  rw [mul_add,mul_one,cos_add,turn_center.1,turn_center.2]
  ring

end DOS

end Kondo
