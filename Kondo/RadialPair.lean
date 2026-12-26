module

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


theorem side (hu : ‖u‖=1) (hv : ‖v‖=1)
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hc : ‖c‖=1) :
    dotR (conj u*a) (conj v*b) + dotR (u*a) (v*b) ≤
      2*dotR a b + ‖u-v‖^2*(1/2+‖a+b+c‖) := by
  rw [mid_dot hu hv]
  nlinarith only [mul_le_mul_of_nonneg_left (lower_dot ha hb hc) (sq_nonneg ‖u-v‖)]

theorem pair (hu : ‖u‖=1) (hv : ‖v‖=1) (ha : ‖a‖=1) (hb : ‖b‖=1) :
    (‖1+conj u*a+conj v*b‖^2 + ‖1+u*a+v*b‖^2)/2 ≤
      ‖1+a+b‖^2 + scatter 1 u v*(1/2+‖1+a+b‖) := by
  have h1 := side norm_one hu norm_one ha hb
  have h2 := side norm_one hv norm_one hb ha
  have h3 := side hu hv ha hb norm_one
  rw [add_right_comm (1:ℂ)] at h2
  rw [add_comm _ (1:ℂ),← add_assoc] at h3
  simp only [map_one,one_mul] at h1 h2
  simp only [scatter,dthree,norm_mul,Complex.norm_conj,hu,hv,one_mul]
  linarith only [h1,h2,h3]

theorem pair_shift (hu : ‖u‖=1) (hv : ‖v‖=1)
    {k : Torus N} (hk : u^2=root k.1) (hk' : v^2=root k.2) (j : Torus N) :
    (‖honeyF j‖^2+‖honeyF (j+k)‖^2)/2 ≤
    ‖pivot u v j‖^2 + scatter 1 u v*(1/2+‖pivot u v j‖) := by
  have ha : ‖u*root j.1‖=1 := by rw [norm_mul,hu,root_norm,one_mul]
  have hb : ‖v*root j.2‖=1 := by rw [norm_mul,hv,root_norm,one_mul]
  rw [first hu hv j,last hk hk' j]
  simp only [pivot,pow_two u,pow_two v,mul_assoc]
  exact pair hu hv ha hb

end Radial

end Kondo
