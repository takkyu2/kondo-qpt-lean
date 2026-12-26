module

public import Kondo.SpringSides
public import Kondo.SpringWeight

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


theorem middle_dot (_hu : ‖u‖=1) (_hv : ‖v‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    -(1/2+‖1+a+b‖/2)*scatter 1 u v ≤
      ‖1-u‖^2*dotR 1 a+‖1-v‖^2*dotR 1 b+‖u-v‖^2*dotR a b := by
  have hh := dthree 1 a b
  rw [norm_one,ha,hb] at hh
  apply weight (norm_nonneg _) (by positivity) rfl (sides _ _ _) (by linarith only [hh])
  rw [gram ha hb]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (harmonic_bound ha hb) 2) _

theorem pair_half (hu : ‖u‖=1) (hv : ‖v‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    (‖1+conj u*a+conj v*b‖^2 + ‖1+u*a+v*b‖^2)/2 ≤
      ‖1+a+b‖^2 + scatter 1 u v*(1/2+‖1+a+b‖/2) := by
  have h1 := mid_dot norm_one hu 1 a
  have h2 := mid_dot norm_one hv 1 b
  have h3 := mid_dot hu hv a b
  simp only [map_one,one_mul] at h1 h2
  have ht := middle_dot hu hv ha hb
  simp only [dthree,norm_mul,Complex.norm_conj,hu,hv,one_mul]
  linarith only [h1,h2,h3,ht]

theorem pair_shift (hu : ‖u‖=1) (hv : ‖v‖=1)
    {k : Torus N} (hk : u^2=root k.1) (hk' : v^2=root k.2) (j : Torus N) :
    (‖honeyF j‖^2+‖honeyF (j+k)‖^2)/2 ≤
    ‖pivot u v j‖^2 + scatter 1 u v*(1/2+‖pivot u v j‖/2) := by
  have ha : ‖u*root j.1‖=1 := by rw [norm_mul,hu,root_norm,one_mul]
  have hb : ‖v*root j.2‖=1 := by rw [norm_mul,hv,root_norm,one_mul]
  rw [first hu hv j,last hk hk' j]
  simp only [pivot,pow_two u,pow_two v,mul_assoc]
  exact pair_half hu hv ha hb


end Spring

end Kondo
