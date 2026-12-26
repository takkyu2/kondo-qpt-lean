module

public import Kondo.WaveBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

def main (p : ℝ) := 0.08155+0.5328*p+1.076*p^2+0.62*p^3
def link (p : ℝ) := 0.1643+0.1637*p
def tail (t : ℝ) :=
  1.13*t^10+2.16*t^125+2.1*t^512+5.35*t^1350+11.6*t^4608+174*t^18432
def bound (a b : ℝ) := 4*a*b+(max 0 (a-b))^2

theorem main_pos (hp : 0 ≤ p) : 0 ≤ main p := by unfold main; positivity
theorem link_pos (hp : -1 ≤ p) : 0 ≤ link p := by unfold link; linarith
theorem tail_pos (ht : 0 ≤ t) : 0 ≤ tail t := by unfold tail; positivity

theorem main_mono (hx : 0 ≤ x) (h : x ≤ y) : main x ≤ main y := by
  unfold main
  gcongr

theorem link_mono (h : x ≤ y) : link x ≤ link y := by unfold link; gcongr

theorem payment (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : x^2 ≤ bound a b) : √r*x ≤ a+b*r := by
  have hy := sqrt_nonneg r
  have hh := Real.sq_sqrt hr
  have hu : √r ≤ 1 := (sqrt_le_left one_pos.le).mpr (by linarith)
  unfold bound at hx
  rcases le_total a b with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),zero_pow (by decide : 2 ≠ 0),add_zero] at hx
    have hs : (√r*x)^2 ≤ (a+b*r)^2 := by
      rw [mul_pow,hh]
      linarith only [mul_le_mul_of_nonneg_left hx hr,sq_nonneg (a-b*r)]
    exact le_of_sq_le_sq hs (by positivity)
  rw [max_eq_right (sub_nonneg.mpr h)] at hx
  have hv := le_of_sq_le_sq (show x^2 ≤ (a+b)^2 by linarith) (by positivity)
  have hl : b*√r ≤ a := (mul_le_of_le_one_right hb hu).trans h
  linarith only [mul_le_mul_of_nonneg_left hv hy,mul_nonneg (sub_nonneg.mpr hu)
    (sub_nonneg.mpr hl),congrArg (b * ·) hh]

end Gull

end Kondo
