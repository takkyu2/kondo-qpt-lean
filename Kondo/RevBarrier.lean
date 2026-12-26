module

public import Kondo.ReturnHoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

def relation (n x y z : ℝ) :=
  9*(n+1)^2*z - (17*n*(n+1)+6)*y + 8*n^2*x = 0

theorem slow {t : ℝ} (ht : 100 ≤ t) (hy : 0 ≤ y)
    (hr : relation t x y z)
    (hl : (t-4)*x ≤ (t-3)*y) : (t-3)*y ≤ (t-2)*z := by
  unfold relation at hr
  have h1 : 0 < t-4 := by linarith
  have h2 : 0 < t-2 := by linarith
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 9*(t+1)^2*(t-4) by positivity)
  have hh := mul_nonneg (show 0 ≤ t^2-53*t-60 by nlinarith) hy
  linear_combination 8*t^2*(t-2)*hl - (t-4)*(t-2)*hr + hh

theorem fast {t : ℝ} (ht : 100 ≤ t) (hy : 0 ≤ y)
    (hr : relation t x y z)
    (hl : (t-2)*y ≤ (t-3)*x) : (t-1)*z ≤ (t-2)*y := by
  unfold relation at hr
  have h1 : 0 < t-3 := by linarith
  have h2 : 0 < t-1 := by linarith
  have hp : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 9*(t+1)^2*(t-3) by positivity)
  have hh := mul_nonneg (show 0 ≤ 36*t+36 by positivity) hy
  linear_combination 8*t^2*(t-1)*hl + (t-3)*(t-1)*hr + hh

end Reverse

end Kondo
