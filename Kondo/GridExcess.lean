module

public import Kondo.GridPower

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

def excess (x : ℝ) := x^80 * (1+x)/2 * (1-x)⁻¹

theorem neg_part (hx : -1 ≤ x) (hy : x ≤ 0) : excess x ≤ 0.058*x^4 := by
  have ha := mono_bound (neg_nonneg.mpr hy) (by linarith only [hx] : -x ≤ 1) 76
  rw [sub_neg_eq_add,Even.neg_pow (show Even 76 by decide)] at ha
  norm_num at ha
  rw [excess,← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-x),show 80=4+76 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ x^4 by positivity),
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x^4 by positivity) hy,show 0 ≤ x^4 by positivity]

theorem pos_part (hx : 0 ≤ x) (hy : x ≤ 0.93) : excess x ≤ 0.058*x^4 := by
  have he : x^76 ≤ 0.058*(1-x) := by
    apply (pow_le_pow_left₀ hx hy 76).trans
    linarith only [hy]
  rw [excess,← div_eq_mul_inv,div_le_iff₀ (by linarith : 0 < 1-x),show 80=4+76 by decide,pow_add]
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_left (show 1+x ≤ 2 by linarith) (show 0 ≤ x^4*x^76 by positivity)]

end Grid

end Kondo
