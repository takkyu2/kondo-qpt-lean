module

public import Kondo.RoutePoly

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

variable {h : ℕ → Z → ℝ} {u : Z → ℝ}

theorem remainder (hq : 0 ≤ q) (hh : Evolves q h) (hu : ∀ z, |u z| ≤ 2)
    (he : ∀ z, Inside m z → (s^2+(6+q))*u z = h 0 z + stepOp q u z)
    (hn : n+r ≤ m) {z : Z} (hz : Inside r z) :
    |u z - portion s q h n z| ≤ 2 * CWalk.baseAt (6+q) s ^ n := by
  induction n generalizing r z with
  | zero => simpa only [portion,range_zero,sum_empty,sub_zero,pow_zero,mul_one] using hu z
  | succ n ih =>
    have hp : 0 < s^2+(6+q) := by positivity
    have ht : Inside m z := fun a => (hz a).trans (by omega)
    have hl : u z - portion s q h (n+1) z =
        stepOp q (fun y => u y + (-1)*portion s q h n y) z / (s^2+(6+q)) := by
      rw [next_sum _ _ _ hh,linear,sub_div' hp.ne']
      congr 1
      linarith only [he z ht]
    rw [hl,abs_div,abs_of_pos hp]
    have hb := step_cap (f := fun y => u y + (-1)*portion s q h n y)
      (B := 2*CWalk.baseAt (6+q) s ^ n) hq (fun y hy => by
        rw [neg_one_mul,← sub_eq_add_neg]
        exact ih (by omega) hy) hz
    refine (div_le_div_of_nonneg_right hb hp.le).trans_eq ?_
    rw [pow_succ]
    unfold CWalk.baseAt
    ring

end Routes

end Kondo
