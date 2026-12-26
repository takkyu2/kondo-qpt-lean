module

public import Kondo.RadialMoment
public import Kondo.RadialDot
public import Kondo.RadialLength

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


def len (x y : ℂ) := ‖x‖^2+‖y‖^2

def rootMean (u v : ℂ) (w : ℝ) : ℂ :=
  (1+u^2+v^2) - ((1-w:ℝ):ℂ)*(1+u+v)^2/3

def radius (u v : ℂ) (w : ℝ) :=
  3 - (1-w)*‖1+u+v‖^2/3

theorem term_eq (a x y : ℂ) :
    ‖terms x y a‖^2 = len x y * ‖a‖^2 - 2*dotR x (y*a^2) := by
  rw [terms,dminus,norm_mul,norm_mul,Complex.norm_conj,len]
  have hd : dotR (x*conj a) (y*a) = dotR x (y*a^2) := by
    simp only [dotR,map_mul,map_pow]
    congr 1
    ring
  rw [hd]
  ring

theorem terms_eq (u v x y : ℂ) :
    x-y+terms x y u+terms x y v = terms x y (1+u+v) := by
  simp only [terms,map_add,map_one]
  ring

theorem weighted (hu : ‖u‖=1) (hv : ‖v‖=1) (x y : ℂ) (w : ℝ) :
    var x y u v + w*av x y u v =
    len x y * radius u v w - 2*dotR x (y*rootMean u v w) := by
  unfold var size av mean radius
  rw [terms_eq,term_eq,term_eq,term_eq,hu,hv,dminus]
  simp only [rootMean,dotR,map_add,map_mul,map_sub,map_one,map_div₀,map_pow,
    Complex.conj_ofReal,map_ofNat,len,Complex.mul_re,Complex.mul_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
  ring

theorem pair_fee (hu : ‖u‖=1) (hv : ‖v‖=1) (x y : ℂ) (w : ℝ) :
    len x y * (radius u v w - ‖rootMean u v w‖) ≤ var x y u v + w*av x y u v := by
  rw [weighted hu hv]
  have hd := Complex.re_le_norm (x*conj (y*rootMean u v w))
  rw [norm_mul,Complex.norm_conj,norm_mul] at hd
  unfold len dotR
  nlinarith only [hd,mul_nonneg (sq_nonneg (‖x‖-‖y‖)) (norm_nonneg (rootMean u v w))]

end Radial

end Kondo
