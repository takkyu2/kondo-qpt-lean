module

public import Kondo.GridLower
public import Kondo.GridGiven

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

def polynomial (x y z : ℝ) :=
  52794928*(x+y+z) - ((478212352-52794928)/6)*(x^2+y^2+z^2) -
    122667680*(x*y+x*z+y*z)

theorem polynomial_sum (x y z : ℝ) :
    (∑ e ∈ table, val e * estimate e.1 x y z) = polynomial x y z := by
  have hp (e : Entry) : val e * estimate e.1 x y z =
      val e * ((e.1.1:ℝ)^2) * (x+x^2/6) +
      val e * ((e.1.2.1:ℝ)^2) * (y+y^2/6) +
      val e * ((e.1.2.2:ℝ)^2) * (z+z^2/6) +
      val e * ((e.1.1:ℝ)^4) * (-x^2/6) +
      val e * ((e.1.2.1:ℝ)^4) * (-y^2/6) +
      val e * ((e.1.2.2:ℝ)^4) * (-z^2/6) +
      val e * ((e.1.1:ℝ)^2*(e.1.2.1:ℝ)^2) * (-x*y) +
      val e * ((e.1.1:ℝ)^2*(e.1.2.2:ℝ)^2) * (-x*z) +
      val e * ((e.1.2.1:ℝ)^2*(e.1.2.2:ℝ)^2) * (-y*z) := by
    unfold estimate bound
    ring
  simp only [hp,sum_add_distrib,← Finset.sum_mul,sum1,sum2,sum3,sum4,sum5,sum6,sum7,sum8,sum9]
  unfold polynomial
  ring

theorem polynomial_min (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    59105652*(2.679*((x+y+z)/3) - 10.8*((x+y+z)/3)^2) ≤ polynomial x y z := by
  unfold polynomial
  linarith only [hx,hy,hz,sq_nonneg x,sq_nonneg y,sq_nonneg z,mul_nonneg hx hy,
    mul_nonneg hx hz,mul_nonneg hy hz]

variable [NeZero N]

theorem profile_loss (k : Axis → ZMod N) :
    ∑ e ∈ table, val e * (1 - shape k e.1) = 59105652 * (1-profile k) := by
  simp only [mul_sub,mul_one,sum_sub_distrib,sum0,profile]
  rw [mul_div_cancel₀ _ (by norm_num : (59105652:ℝ) ≠ 0)]
  rfl

end Grid

end Kondo
