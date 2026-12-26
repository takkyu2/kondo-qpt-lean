module

public import Kondo.RadialSym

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

def size (a b c : ℂ) := ‖a‖^2+‖b‖^2+‖c‖^2
def mean (a b c : ℂ) := ‖a+b+c‖^2/3

theorem six (a b c : ℂ) (j : Torus N) :
    ‖tri a b c j‖^2 + ‖tri b a c j‖^2 + ‖tri a c b j‖^2 +
      ‖tri b c a j‖^2 + ‖tri c a b j‖^2 + ‖tri c b a j‖^2 =
    6*((3/2)*rev j*(size a b c-mean a b c)+3*band j*mean a b c) := by
  have hh (z : ZMod N) : root z*conj (root z) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm]; norm_num
  apply Complex.ofReal_injective
  simp only [size,mean,tri,rev,band,honeyF,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_ofNat,show ∀ z : ℂ, (‖z‖:ℂ)^2 = z*conj z by
      intro z; rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow],map_add,map_mul,map_one]
  linear_combination
    (3*(a*conj a+b*conj b+c*conj c) - (a+b+c)*(conj a+conj b+conj c)) * hh j.1 +
    (3*(a*conj a+b*conj b+c*conj c) - (a+b+c)*(conj a+conj b+conj c)) * hh j.2

end Radial

end Kondo
