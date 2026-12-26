module

public import Kondo.WickCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I V : Type} [Fintype V] {C : I → I → ℝ}
  {b d r a t : ℝ} {x y : I} {A B W : List I} {G : List I → ℝ}

def phase (n : ℕ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun m a => (-1:ℝ)^m*a) n

@[simp] theorem phase_zero : phase 0 = 1 := rfl

theorem phase_succ (n : ℕ) : phase (n+1) = (-1)^n * phase n := rfl

@[simp] theorem phase_abs (n : ℕ) : |phase n| = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [phase_succ,abs_mul,abs_pow,ih]

theorem phase_step (n : ℕ) : phase (n+2) = -phase n := by
  rw [phase_succ,phase_succ,pow_succ,mul_neg_one,neg_mul,← mul_assoc,
    ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul]

/-- Removing one contraction lowers word length by one. -/
theorem cut_phase (C : I → I → ℝ) (x : I) (A : List I) (f : List I → ℝ) :
    cut C x A (fun w => phase w.length * f w) = -(phase (A.length+1) * cut C x A f) := by
  rw [← neg_mul,← smul_eq_mul,← cut_factor]
  refine cut_congr fun w hw => ?_
  rw [← hw,phase_step,neg_neg,smul_eq_mul]

end Wick

end Kondo
