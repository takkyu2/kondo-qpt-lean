module

public import Kondo.RadialMid

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


def dotR (u v : ℂ) := (u*conj v).re

theorem dplus (a b : ℂ) : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 + 2*dotR a b := by
  simp only [dotR,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,
    Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem dminus (a b : ℂ) : ‖a-b‖^2 = ‖a‖^2 + ‖b‖^2 - 2*dotR a b := by
  simp only [dotR,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem dthree (a b c : ℂ) :
    ‖a+b+c‖^2 = ‖a‖^2+‖b‖^2+‖c‖^2 + 2*(dotR a b + dotR a c + dotR b c) := by
  rw [dplus,dplus]
  simp only [dotR,add_mul,Complex.add_re]
  ring

theorem lower_dot (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    -(1/2+‖a+b+c‖) ≤ dotR a b := by
  have ht := norm_sub_le (a+b+c) (a+b)
  rw [add_sub_cancel_left,hc] at ht
  have he := dplus a b
  rw [ha,hb] at he
  nlinarith [sq_nonneg (‖a+b‖-1)]

theorem mid_dot (hu : ‖u‖=1) (hv : ‖v‖=1) (a b : ℂ) :
    dotR (conj u*a) (conj v*b) + dotR (u*a) (v*b) = (2-‖u-v‖^2)*dotR a b := by
  rw [dminus,hu,hv]
  simp only [dotR,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

end Radial

end Kondo
