module

public import Kondo.ArcTrig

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

theorem left_far (hd : 1/4 ≤ d) (hd' : d ≤ 1) :
    (1+8*d)/3 ≤ 1 + 2*cos (2*π/3*(1-d)) := by
  have hh := one_sub_mul_le_cos (show 0 ≤ 2*π/3*(1-d) from
      mul_nonneg (by positivity) (sub_nonneg.mpr hd'))
    (by linarith [mul_le_mul_of_nonneg_left hd pi_pos.le])
  rw [show 2/π * (2*π/3*(1-d)) = 4/3*(1-d) by field_simp; ring] at hh
  linarith

theorem left_coast (hd : 0 ≤ d) (hd' : d ≤ 1/4) :
    (3.62-0.665*d)*d ≤ 1 + 2*cos (2*π/3*(1-d)) := by
  rw [turn_minus]
  linarith only [turn_sine hd,cos_le_one (2*π/3*d),mul_le_mul_of_nonneg_right hd' (sq_nonneg d)]

theorem right_coast (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    (3.62-3.53*d)*d ≤ -(1 + 2*cos (2*π/3*(1+d))) := by
  rw [turn_plus]
  linarith only [turn_sine hd,turn_cos d,mul_le_mul_of_nonneg_right hd' (sq_nonneg d)]

theorem left_tight (hd : 0 ≤ d) (hd' : d ≤ 1) :
    d ≤ |1 + 2*cos (2*π/3*(1-d))| * (0.285+0.05*d) := by
  have h0 : 0 ≤ 0.285+0.05*d := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) h0)
  rcases le_total d (1/4) with h|h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (left_coast hd h) h0)
    rw [mul_right_comm]
    apply le_mul_of_one_le_left hd
    nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (left_far h hd') h0)
  linarith only [sq_nonneg (d - 0.8375)]

theorem right_tight (hd : 0 ≤ d) (hd' : d ≤ 1/2) :
    d ≤ |1 + 2*cos (2*π/3*(1+d))| * (0.285+0.52*d) := by
  have h0 : 0 ≤ 0.285+0.52*d := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((right_coast hd hd').trans (neg_le_abs _)) h0)
  rw [mul_right_comm]
  apply le_mul_of_one_le_left hd
  nlinarith

end DOS

end Kondo
