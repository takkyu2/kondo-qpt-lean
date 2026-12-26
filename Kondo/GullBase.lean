module

public import Kondo.GullRule
public import Kondo.GullPolys

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem main_nn (hp : -1 ≤ p) : 0 ≤ main p := by
  rw [show main p = 0.62*(p+1)*(p+0.36)^2+0.0096*(p+0.315)^2+0.00024544 by
    unfold main
    ring]
  have ht : 0 ≤ p+1 := by linarith
  positivity

theorem core (hu : p ≤ 3/4)
    (hv : 0 ≤ b*(1-p-0.0026*share (1-p))-share (1-p)^2) (hb : 0 ≤ b) :
    cost (1-p)^2 ≤ b := by
  have hy : 0.01 ≤ 1-p := by linarith
  have hy' : 0 ≤ 1-p := by linarith
  by_cases h : share (1-p) ≤ 0
  · rw [silent hy' h]
    simpa using hb
  have hw := (parts hy').2.1
  rw [max_eq_right (le_of_not_ge h)] at hw
  exact dominates hy' (lt_of_not_ge h) hw (by norm_num) hb (sharp hy) (by linarith only [hv])

end Gull

end Kondo
