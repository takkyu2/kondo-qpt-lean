module

public import Kondo.RevSquare
public import Kondo.RevPrefix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

theorem even_val (hv : 160 < N) :
    2.16267 ≤ evenSum N 160 ∧ evenSum N 160 ≤ 2.16269 := by
  have hh := weighted_sum evenInt (by norm_num : 0 < 36) 160
  simp only [Nat.cast_ofNat] at hh
  have he : evenSum N 160 = weighted evenInt 36 160 / (36:ℝ)^160 := by
    rw [hh,evenSum]
    exact sum_congr rfl fun i hi => even_digit (mem_range.mp hi) hv
  have hc : (216267:ℝ) * 36^160 ≤ (weighted evenInt 36 160:ℝ)*100000 ∧
      (weighted evenInt 36 160:ℝ)*100000 ≤ 216269*36^160 := by exact_mod_cast eval_even
  rw [he,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  generalize weighted evenInt 36 160 = a at *
  constructor <;> linarith

theorem odd_val (hv : 160 < N) :
    0.23402 ≤ oddSum N 160 ∧ oddSum N 160 ≤ 0.23404 := by
  have hh := weighted_sum oddInt (by norm_num : 0 < 36) 160
  simp only [Nat.cast_ofNat] at hh
  have he : oddSum N 160 = weighted oddInt 36 160 / (36:ℝ)^160 / 324 := by
    rw [hh,oddSum,Finset.sum_div]
    exact sum_congr rfl fun i hi => odd_digit (mem_range.mp hi) hv
  have hc : (23402:ℝ) * 36^160*324 ≤ (weighted oddInt 36 160:ℝ)*100000 ∧
      (weighted oddInt 36 160:ℝ)*100000 ≤ 23404*36^160*324 := by exact_mod_cast eval_odd
  rw [he,div_div,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  generalize weighted oddInt 36 160 = a at *
  constructor <;> linarith

theorem wall_cap : wall 160 ≤ 0.04457 := by
  have hu : (cb 160:ℝ)*1000000 ≤ 44569*4^160 := by exact_mod_cast integers.2.2.2
  rw [wall_formula,div_le_iff₀ (by positivity)]
  generalize cb 160 = a at *
  linarith only [hu]

end Reverse

end Kondo
