module

public import Kondo.ReefSample
public import Kondo.ReefSame
public import Kondo.ReefAcross
public import Kondo.ReefCap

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


open Reverse Axis Diffusion
variable {L : ℕ} {d : ℝ}

def complement (k : Torus N) := 1-‖honeyF k‖^2/9

def gain (k : Torus N) := volume sameSide - (pattern sameSide (root k.1) (root k.2)).re

theorem same_exact (k : Torus N) (a : ℂ) :
    sample sameSide (loss k a a) = 2*gain k*‖a‖^2 := by
  have hmul (t : ℝ) (z : ℂ) : ((t:ℂ)*z).re = t*z.re := by simp
  rw [evaluate,mul_comm (conj a) a,Complex.mul_conj,Complex.normSq_eq_norm_sq,hmul,gain]
  ring

theorem across_floor (k : Torus N) (a b : ℂ) :
    (aim (complement k)-gain k)*(‖a‖^2+‖b‖^2) ≤ sample across (loss k a b) := by
  have hx := root_norm k.1
  have hy := root_norm k.2
  have hh := cap hx hy
  have hu := Complex.re_le_norm ((conj a*b)*amplitude (root k.1) (root k.2))
  rw [norm_mul,norm_mul,Complex.norm_conj] at hu
  have h2 := mul_le_mul_of_nonneg_right
    (show 2*‖a‖*‖b‖ ≤ ‖a‖^2+‖b‖^2 by linarith [sq_nonneg (‖a‖-‖b‖)])
    (norm_nonneg (amplitude (root k.1) (root k.2)))
  rw [evaluate,across_pattern hx hy,gain,same_pattern hx hy,volumes.2]
  unfold margin at hh
  unfold complement honeyF
  unfold base
  unfold base at hh
  linarith only [hu,h2,mul_le_mul_of_nonneg_right hh
    (by positivity : 0 ≤ ‖a‖^2+‖b‖^2)]

end Reef

end Kondo
