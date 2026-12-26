module

public import Kondo.ReefPattern

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis
variable {L : ℕ} {d : ℝ}

set_option maxHeartbeats 1800000 in
theorem same_pattern (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    volume sameSide - (pattern sameSide x y).re =
      114*(9-‖base x y‖^2)+53*(6*‖base x y‖^2-2*triple x y) := by
  rw [volumes.1]
  apply Complex.ofReal_injective
  unfold triple
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,sqval,reval]
  norm_num [pattern,sameSide,three,six]
  simp only [base,map_add,map_one,map_ofNat]
  simp only [invert hx,invert hy]
  have xx := nz hx
  have yy := nz hy
  field_simp
  ring

end Reef

end Kondo
