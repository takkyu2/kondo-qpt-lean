module

public import Kondo.RevWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

def cb : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun n a => 2*(2*n+1)*a/(n+1))

theorem cb_zero : cb 0 = 1 := rfl
theorem cb_succ (n : ℕ) : cb (n+1) = 2*(2*n+1)*cb n/(n+1) := rfl

theorem central (n : ℕ) : cb n = n.centralBinom := by
  induction n with
  | zero => rw [cb_zero,Nat.centralBinom_zero]
  | succ n ih =>
    rw [cb_succ,ih,← Nat.succ_mul_centralBinom_succ,Nat.mul_div_cancel_left _ (by omega)]

theorem wall_formula (n : ℕ) : wall n = cb n/(4:ℝ)^n := by
  simp only [central]
  induction n with
  | zero => simp [wall_zero]
  | succ n ih =>
    have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
    push_cast at he
    rw [wall_succ,ih,pow_succ]
    field_simp
    linarith only [he]

theorem wall_le (n : ℕ) : (n+1:ℝ)*(wall n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [wall_zero]
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,wall_succ]
    apply le_trans _ ih
    field_simp
    nlinarith [mul_nonneg (show 0 ≤ 3*(n:ℝ)+2 by positivity) (sq_nonneg (wall n))]

end Reverse

end Kondo
