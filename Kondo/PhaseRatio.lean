module

public import Kondo.Poisson

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

def gapD (s r : ℝ) := Real.sqrt ((s^2+(r+1)^2)*(s^2+(r-1)^2))

def hub (s r : ℝ) := (s^2+r^2+1+gapD s r)/2

def ratio (s : ℝ) (z : ℂ) := -conj z / (hub s ‖z‖:ℂ)

theorem gapD_sq (hs : 0 < s) (r : ℝ) :
    gapD s r ^ 2 = (s^2+r^2+1)^2 - 4*r^2 := by
  rw [gapD,Real.sq_sqrt (by positivity)]
  ring

theorem gapD_two (hs : 0 < s) (r : ℝ) : 2*s ≤ gapD s r := by
  apply le_of_sq_le_sq _ (show 0 ≤ gapD s r from Real.sqrt_nonneg _)
  rw [gapD_sq hs]
  linarith only [sq_nonneg (s^2+r^2-1)]

theorem gapD_pos (hs : 0 < s) (r : ℝ) : 0 < gapD s r :=
  (by positivity : 0 < 2*s).trans_le (gapD_two hs r)

theorem hub_low (hs : 0 < s) (r : ℝ) : r + s ≤ hub s r := by
  rw [hub]
  linarith [gapD_two hs r,sq_nonneg (r-1),sq_nonneg s]

theorem hub_pos (hs : 0 < s) (hr : 0 ≤ r) : 0 < hub s r :=
  (by positivity : 0 < r+s).trans_le (hub_low hs r)

theorem hub_quad (hs : 0 < s) (r : ℝ) :
    hub s r ^ 2 + r^2 = (s^2+r^2+1)*hub s r := by
  unfold hub
  linear_combination gapD_sq hs r / 4

theorem hub_det (hs : 0 < s) (r : ℝ) :
    hub s r ^ 2 - r^2 = gapD s r*hub s r := by
  unfold hub
  linear_combination -gapD_sq hs r / 4

theorem ratio_norm (hs : 0 < s) (z : ℂ) :
    ‖ratio s z‖ = ‖z‖ / hub s ‖z‖ := by
  rw [ratio,norm_div,norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (hub_pos hs (norm_nonneg z))]

theorem ratio_lt (hs : 0 < s) (z : ℂ) : ‖ratio s z‖ < 1 := by
  rw [ratio_norm hs,div_lt_iff₀ (hub_pos hs (norm_nonneg z))]
  linarith [hub_low hs ‖z‖]

theorem ratio_scale (hs : 0 < s) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (1+s/2)*‖ratio s z‖ ≤ 1 := by
  rw [ratio_norm hs,← mul_div_assoc,div_le_iff₀ (hub_pos hs (norm_nonneg z))]
  linarith [hub_low hs ‖z‖,mul_le_mul_of_nonneg_left hz hs.le]

end DOS

end Kondo
