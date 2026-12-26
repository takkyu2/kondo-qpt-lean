module

public import Kondo.GridLoss

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
variable [NeZero N]

def estimate (p : Point) (x y z : ℝ) := bound x p.1 + bound y p.2.1 + bound z p.2.2 -
  ((p.1:ℝ)^2*x*((p.2.1:ℝ)^2*y) + (p.1:ℝ)^2*x*((p.2.2:ℝ)^2*z) +
    (p.2.1:ℝ)^2*y*((p.2.2:ℝ)^2*z))

theorem shape_estimate (k : Axis → ZMod N) (p : Point) :
    estimate p (loss (k 0) 1) (loss (k 1) 1) (loss (k 2) 1) ≤ 1-shape k p := by
  have hh := shape_gap (loss_nonneg (k 0) p.1) (loss_nonneg (k 1) p.2.1)
    (loss_nonneg (k 2) p.2.2) (lower _ _).1 (lower _ _).1 (lower _ _).1
    (loss_cap _ _).1 (loss_cap _ _).1 (loss_cap _ _).1
  simpa only [estimate,shape,loss,sub_sub_cancel] using hh

theorem shape_le (k : Axis → ZMod N) (p : Point) : shape k p ≤ 1 := by
  have hx : |shape k p| ≤ 1 := by
    rw [shape,abs_mul,abs_mul]
    refine (mul_le_of_le_one_right (by positivity) (cosN_abs _ _)).trans ?_
    exact (mul_le_of_le_one_right (abs_nonneg _) (cosN_abs _ _)).trans (cosN_abs _ _)
  exact le_of_abs_le hx

end Grid

end Kondo
