module

public import Kondo.RevCentral
public import Kondo.RevExact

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

def part : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n a => 36*a+36*(digit n * cb n))

theorem part_zero : part 0 = 0 := rfl
theorem part_succ (n : ℕ) : part (n+1) = 36*part n+36*(digit n * cb n) := rfl

def acc (N : ℕ) [NeZero N] (m : ℕ) := ∑ n ∈ range m, mom N n * wall n

theorem part_eq (hn : n ≤ 160) (hv : n ≤ N) :
    acc N n = part n/(36:ℝ)^n := by
  unfold acc
  induction n with
  | zero => simp [part_zero]
  | succ n ih =>
    rw [sum_range_succ,ih (by omega) (by omega),part_succ,wall_formula,
      exact_moment check_160 (by omega : n ≤ 160+1) (by omega : n < N)]
    push_cast
    rw [pow_succ,show (36:ℝ)^n=9^n*4^n by rw [← mul_pow]; norm_num]
    field_simp

end Reverse

end Kondo
