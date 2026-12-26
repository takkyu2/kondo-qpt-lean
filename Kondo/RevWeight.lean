module

public import Kondo.RevIntegral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

theorem wall_half (n : ℕ) : wall n - wall (n+1) = wall n/(2*(n+1:ℝ)) := by
  have hv := wall_step n
  rw [mul_comm 2,div_mul_eq_div_div]
  linarith only [hv]

theorem w_even (i j : ℕ) (s : ℝ) :
    s^2 * (w i s * w j s) = w (i+j) s - w (i+j+1) s := by
  simp only [w,pow_add,pow_one,base]
  field_simp
  ring

theorem w_odd (i j : ℕ) (s : ℝ) :
    9 * (w i s * w j s) = w (i+j+1) s := by
  simp only [w,pow_add,pow_one,base]
  field_simp

def raise (n : ℕ) (s : ℝ) := w n s - w (n+1) s

theorem raise_nn (n : ℕ) (s : ℝ) : 0 ≤ raise n s := by
  unfold raise
  rw [← show s^2 * (w n s * w 0 s) = w n s - w (n+1) s from w_even n 0 s]
  exact mul_nonneg (sq_nonneg s) (mul_nonneg (w_pos n s).le (w_pos 0 s).le)

theorem raise_integrable (n : ℕ) : IntegrableOn (raise n) (Ioi 0) :=
  (w_int n).sub (w_int (n+1))

theorem raise_integral (n : ℕ) :
    (∫ s in Ioi 0, raise n s) = (π/12)*(wall n/(n+1:ℝ)) := by
  unfold raise
  rw [integral_sub (w_int _) (w_int _),w_integral,w_integral,← mul_sub,wall_half]
  field_simp
  ring

end Reverse

end Kondo
