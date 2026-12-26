module

public import Kondo.ReefPhase
public import Kondo.ReefShape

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


def packet (a b : ℝ) (z h : ℂ) :=
  (a:ℂ)*z+(b:ℂ)*h*conj z^2+46*z^4*conj h

set_option maxHeartbeats 1200000 in
theorem packet_sq (a b : ℝ) (z h : ℂ) (hh : ‖h‖ = 1) (s t : ℝ)
    (hs : s = ‖z‖^2) (ht : t = (z^3*conj h).re) :
    ‖packet a b z h‖^2 =
      a^2*s+b^2*s^2+46^2*s^4+2*a*(b+46*s)*t+2*46*b*(2*t^2-s^3) := by
  apply Complex.ofReal_injective
  rw [sqval]
  push_cast
  rw [hs,sqval,ht,reval]
  simp only [packet,map_mul,map_add,map_pow,starRingEnd_self_apply,Complex.conj_ofReal,map_ofNat]
  simp only [invert hh]
  have h0 := nz hh
  field_simp
  ring

def amplitude (x y : ℂ) :=
  packet (leading (‖base x y‖^2)) (trailing (‖base x y‖^2)) (base x y) (x*y)

theorem amplitude_sq (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖amplitude x y‖^2 = length2 (‖base x y‖^2) (triple x y) := by
  unfold amplitude length2
  exact packet_sq _ _ _ _ (by rw [norm_mul,hx,hy,mul_one]) _ _ rfl rfl

end Reef

end Kondo
