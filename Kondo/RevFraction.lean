module

public import Kondo.RevBarrier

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

/-- Integer check of the stable recurrence, with denominator 9^n. -/
def step (n a b : ℕ) := ((17*n*(n+1)+6)*b - 72*n^2*a)/(n+1)^2

def valid (n a b : ℕ) : Bool :=
  ((n+1)^2*step n a b + 72*n^2*a == (17*n*(n+1)+6)*b)

theorem from_step {n a b : ℕ} (hv : valid (n+1) a b) (h : relation (n+1)
    (a/(9:ℝ)^n) (b/(9:ℝ)^(n+1)) z) :
    z = step (n+1) a b / (9:ℝ)^(n+2) := by
  rw [valid,beq_iff_eq] at hv
  have he := congrArg (Nat.cast : ℕ → ℝ) hv
  push_cast at he
  unfold relation at h
  apply (mul_right_cancel₀ (show (9:ℝ)*(n+1+1:ℝ)^2*9^n ≠ 0 by positivity))
  simp only [pow_succ] at h ⊢
  field_simp at h ⊢
  apply (mul_right_cancel₀ (show (n+1+1:ℝ)^2 ≠ 0 by positivity))
  linarith only [h,he]

end Reverse

end Kondo
