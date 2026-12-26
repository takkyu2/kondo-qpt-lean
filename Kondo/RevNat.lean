module

public import Kondo.RevFraction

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

/-- The two consecutive unscaled integer moments up to powers of 9. -/
def pair : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1,6) (fun n a => (a.2,step (n+1) a.1 a.2))

theorem pair_zero : pair 0 = (1,6) := rfl
theorem pair_succ (n : ℕ) : pair (n+1) = ((pair n).2,step (n+1) (pair n).1 (pair n).2) := rfl

def digit (n : ℕ) := (pair n).1

theorem digit_succ (n : ℕ) : digit (n+1) = (pair n).2 := by rw [digit,pair_succ]

theorem digit_step (n : ℕ) : digit (n+2) = step (n+1) (digit n) (digit (n+1)) := by
  rw [digit_succ,digit_succ,pair_succ,digit]

def checked : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n a => a && valid (n+1) (digit n) (digit (n+1)))

theorem checked_zero : checked 0 = true := rfl
theorem checked_succ (n : ℕ) : checked (n+1) = (checked n && valid (n+1) (digit n) (digit (n+1))) := rfl

theorem checked_at (hc : checked m) (hn : n < m) : valid (n+1) (digit n) (digit (n+1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checked_succ,Bool.and_eq_true] at hc
    by_cases he : n=m
    · exact he ▸ hc.2
    exact ih hc.1 (by omega)

end Reverse

end Kondo
