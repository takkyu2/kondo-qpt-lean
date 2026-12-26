module

public import Kondo.ReturnHoney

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

open MeasureTheory Set

def base (s : ℝ) := 9/(s^2+9)
def w (n : ℕ) (s : ℝ) := base s^n/(s^2+9)
def wall : ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℝ) 1 (fun n a => ((2*n+1:ℝ)/(2*n+2:ℝ))*a)

theorem wall_zero : wall 0 = 1 := rfl
theorem wall_succ (n : ℕ) : wall (n+1) = ((2*n+1:ℝ)/(2*n+2:ℝ))*wall n := rfl

theorem wall_pos (n : ℕ) : 0 < wall n := by
  induction n with
  | zero => rw [wall_zero]; norm_num
  | succ n ih => rw [wall_succ]; positivity

theorem wall_step (n : ℕ) : wall n/(n+1:ℝ) = 2*wall n-2*wall (n+1) := by
  rw [wall_succ]
  field_simp
  ring

theorem base_pos (s : ℝ) : 0 < base s := by unfold base; positivity
theorem base_max (s : ℝ) : base s ≤ 1 :=
  (div_le_one (by positivity)).mpr (by nlinarith)

theorem w_pos (n : ℕ) (s : ℝ) : 0 < w n s :=
  div_pos (pow_pos (base_pos s) n) (by positivity)

theorem w_bound (n : ℕ) (s : ℝ) : w n s ≤ 1/(s^2+9) :=
  div_le_div_of_nonneg_right (pow_le_one₀ (base_pos s).le (base_max s)) (by positivity)

theorem w_eq (n : ℕ) (s : ℝ) : w n s = 9^n/(s^2+9)^(n+1) := by
  rw [w,base,div_pow,pow_succ _ n,div_div]

end Reverse

end Kondo
