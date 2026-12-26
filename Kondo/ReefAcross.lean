module

public import Kondo.ReefPattern
public import Kondo.ReefAmp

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
theorem across_pattern (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    pattern across x y = amplitude x y := by
  unfold amplitude packet leading trailing
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,sqval]
  simp only [base,map_add,map_mul,map_one,invert hx,invert hy]
  norm_num [pattern,across,three,six]
  have xx := nz hx
  have yy := nz hy
  field_simp
  ring

end Reef

end Kondo
