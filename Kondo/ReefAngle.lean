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


set_option maxHeartbeats 1200000 in
theorem discriminant (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖(1-x)*(1-y)*(x-y)‖^2 =
      27-18*‖base x y‖^2+8*triple x y-(‖base x y‖^2)^2 := by
  apply Complex.ofReal_injective
  rewrite [sqval,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.ofReal_mul,sqval,Complex.ofReal_pow,sqval,triple,reval]
  simp only [base,map_sub,map_add,map_mul,map_one,map_pow,starRingEnd_self_apply]
  simp only [invert hx,invert hy]
  push_cast
  have xx := nz hx
  have yy := nz hy
  field_simp
  ring

theorem bounds (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    lower (‖base x y‖^2) ≤ triple x y ∧
    triple x y ≤ upper (‖base x y‖/3) := by
  have hu := Complex.re_le_norm (base x y^3*conj (x*y))
  rw [norm_mul,norm_pow,Complex.norm_conj,norm_mul,hx,hy] at hu
  constructor
  · unfold lower
    linarith only [discriminant hx hy,sq_nonneg ‖(1-x)*(1-y)*(x-y)‖]
  unfold triple upper
  linarith only [hu]

end Reef

end Kondo
