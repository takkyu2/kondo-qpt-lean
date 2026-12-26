module

public import Kondo.RadialSix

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

def scatter (a b c : ℂ) := ‖a-b‖^2+‖a-c‖^2+‖b-c‖^2

theorem scatter_eq (a b c : ℂ) :
    scatter a b c = 3*size a b c - ‖a+b+c‖^2 := by
  simp only [size,scatter,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

theorem mean_le (a b c : ℂ) : mean a b c ≤ size a b c := by
  have ht : 0 ≤ scatter a b c := by unfold scatter; positivity
  rw [scatter_eq] at ht
  unfold mean
  linarith

theorem scatter_unit (hu : ‖u‖=1) (hv : ‖v‖=1) :
    scatter 1 u v = 9-‖1+u+v‖^2 := by
  rw [scatter_eq,size,hu,hv,norm_one]
  ring

theorem prod_sum (u v : ℂ) :
    ‖1+u^2+v^2-(1+u+v)^2/3‖ ≤ scatter 1 u v/3 := by
  rw [show 1+u^2+v^2-(1+u+v)^2/3 =
      ((1-u)^2+(1-v)^2+(u-v)^2)/(3:ℂ) by ring,norm_div]
  unfold scatter
  rw [show ‖(3:ℂ)‖ = 3 by norm_num]
  gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow]
  apply add_le_add_left
  rw [← norm_pow,← norm_pow]
  exact norm_add_le _ _

end Radial

end Kondo
