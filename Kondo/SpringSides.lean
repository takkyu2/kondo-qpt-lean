module

public import Kondo.RadialPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


theorem heron (a b : ℂ) : 2*((‖a‖^2)^2+(‖b‖^2)^2+(‖a-b‖^2)^2) ≤
    (‖a‖^2+‖b‖^2+‖a-b‖^2)^2 := by
  have hh : dotR a b ^ 2 ≤ ‖a‖^2*‖b‖^2 := by
    rw [← mul_pow,← Complex.norm_conj b,← norm_mul,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    unfold dotR
    nlinarith
  rw [dminus]
  linarith only [hh]

theorem sides (a b c : ℂ) :
    2*((‖a-b‖^2)^2+(‖a-c‖^2)^2+(‖b-c‖^2)^2) ≤ scatter a b c^2 := by
  simpa only [scatter,sub_sub_sub_cancel_left,norm_sub_rev c b] using heron (a-b) (a-c)

theorem doubled_dot (ha : ‖a‖=1) (hb : ‖b‖=1) :
    dotR (a^2) (b^2) = 2*dotR a b^2-1 := by
  have he : ‖a*conj b‖^2=1 := by rw [norm_mul,Complex.norm_conj,ha,hb]; norm_num
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at he
  rw [dotR,map_pow,← mul_pow,sq (a*conj b),Complex.mul_re,dotR]
  linarith only [he]

theorem second_harmonic (hu : ‖u‖=1) (hv : ‖v‖=1) :
    1+u^2+v^2 = (1+u+v)^2-2*u*v*conj (1+u+v) := by
  rw [map_add,map_add,map_one]
  linear_combination 2*v*(Radial.unit _ hu) + 2*u*(Radial.unit _ hv)

theorem harmonic_bound (hu : ‖u‖=1) (hv : ‖v‖=1) :
    ‖1+u^2+v^2‖ ≤ ‖1+u+v‖^2+2*‖1+u+v‖ := by
  rw [second_harmonic hu hv]
  apply (norm_sub_le _ _).trans
  rw [norm_pow,norm_mul,norm_mul,norm_mul,hu,hv,Complex.norm_conj]
  norm_num

theorem gram (hu : ‖u‖=1) (hv : ‖v‖=1) :
    4*(dotR 1 u^2+dotR 1 v^2+dotR u v^2) = ‖1+u^2+v^2‖^2+3 := by
  have he := dthree ((1:ℂ)^2) (u^2) (v^2)
  rw [doubled_dot norm_one hu,doubled_dot norm_one hv,doubled_dot hu hv,
    one_pow,norm_one,norm_pow,norm_pow,hu,hv] at he
  linarith only [he]

end Spring

end Kondo
