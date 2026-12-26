module

public import Kondo.ReturnBin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Trinomial

open Real

variable {n k : ℕ} {x y z : ℝ}

theorem back_nn (n : ℕ) : 0 ≤ back n := by
  unfold back loops paths bin
  positivity

theorem grow {t : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y)
    (hr : 9*(t+2)^2*z - (10*(t+2)*(t+1)+3)*y + (t+1)^2*x = 0)
    (hl : t*x ≤ (t+1)*y) : (t+1)*y ≤ (t+2)*z := by
  have ht' : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 9*(t+2)*t by positivity)
  have h := mul_nonneg (show 0 ≤ 2*t-1 by linarith) hy
  linear_combination (t+1)^2 * hl - t * hr + h

theorem shrink {t : ℝ} (ht : 1 ≤ t) (hy : 0 ≤ y)
    (hr : 9*(t+2)^2*z - (10*(t+2)*(t+1)+3)*y + (t+1)^2*x = 0)
    (hu : (4*t+5)*y ≤ (4*t+1)*x) :
    (4*(t+1)+5)*z ≤ (4*(t+1)+1)*y := by
  have ht' : 0 < t := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 9*(t+2)^2*(4*t+1) by positivity)
  linear_combination (t+1)^2*(4*t+9)*hu + (4*t+1)*(4*t+9)*hr + 18*hy

end Trinomial

end Kondo
