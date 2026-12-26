module

public import Kondo.WindowBasic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Window

open Kondo.Cubic DOS Real Routes CWalk
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ} {u w f : Cube m → ℝ}

theorem abs_bound (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n m : ℕ) :
    x^n * y^m ≤ 1 := by
  apply le_of_abs_le
  rw [abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hy)).trans
    (pow_le_one₀ (abs_nonneg _) hx)

theorem mid (hy : |y| ≤ 1) (x : ℝ) :
    x^3 * y ≤ 0.275*x^2 + 10/11*x^4 := by
  have hh := mul_nonneg (sq_nonneg (x^2)) (sub_nonneg.mpr
    (show y^2 ≤ 1 by simpa using abs_bound hy hy 2 0))
  linarith only [hh,sq_nonneg (0.55*x-x^2*y)]

theorem poly2 (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (0.98792*x + 0.01208*y)^2 ≤ 0.98792^2*x^2 +
      (2*0.98792^1*0.01208)*(y*x) + 1*0.01208^2 := by
  linarith only [abs_bound hx hy 0 2]

theorem poly3 (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (0.98792*x + 0.01208*y)^3 ≤ 0.98792^3*x^3 +
      (3*0.98792^2*0.01208)*x^2 + 3*0.01208^2 := by
  linarith only [mul_le_of_le_one_right (show 0 ≤ x^2 by positivity) (le_of_abs_le hy),abs_bound hx hy 0 3,abs_bound hx hy 1 2]

theorem poly4 (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (0.98792*x + 0.01208*y)^4 ≤ 0.98792^4*x^4 +
      (4*0.98792^3*0.01208)*(0.275*x^2+10/11*x^4) + 6*0.01208^2 := by
  linarith only [mid hy x,abs_bound hx hy 0 4,abs_bound hx hy 1 3,abs_bound hx hy 2 2]

theorem poly5 (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (0.98792*x + 0.01208*y)^5 ≤ 0.98792^5*x^5 +
      (5*0.98792^4*0.01208)*x^4 + 10*0.01208^2 := by
  linarith only [mul_le_of_le_one_right (show 0 ≤ x^4 by positivity) (le_of_abs_le hy),abs_bound hx hy 0 5,abs_bound hx hy 1 4,abs_bound hx hy 2 3,abs_bound hx hy 3 2]

end Window

end Kondo
