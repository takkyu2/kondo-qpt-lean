module

public import Kondo.ReefInject
public import Kondo.ReefPattern
public import Kondo.ReefRows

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

theorem evaluate (l : List Spot) (k : Torus N) (a b : ℂ) :
    sample l (loss k a b) =
      volume l*(‖a‖^2+‖b‖^2)-2*((conj a*b)*pattern l (root k.1) (root k.2)).re := by
  have hmul (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by simp
  induction l with
  | nil => simp [sample,volume,pattern]
  | cons s l ih =>
    have he : loss k a b (site N s) = ‖a‖^2+‖b‖^2 -
        2*((conj a*b)*(root k.1^s.2.1*root k.2^s.2.2)).re := by
      rw [loss,norm_sub_rev,Bloch.cross,norm_mul,phase_unit,mul_one,
        mul_comm (b*Bloch.phase k (site N s)),← mul_assoc,signal]
      ring
    unfold sample volume pattern at ih ⊢
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      ih,he,mul_add (conj a*b),Complex.add_re,mul_left_comm (conj a*b) (↑s.1),
      ← Complex.ofReal_natCast,hmul]
    ring

end Reef

end Kondo
