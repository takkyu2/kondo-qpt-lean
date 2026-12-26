module

public import Kondo.RevIntSum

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

def capTest : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n a => a && ((n+1)*digit n*10 ≤ 21*9^n))

theorem capTest_zero : capTest 0 = true := rfl
theorem capTest_succ (n : ℕ) : capTest (n+1) = (capTest n && ((n+1)*digit n*10 ≤ 21*9^n)) := rfl

theorem capTest_at (ht : capTest m) (hn : n < m) : (n+1)*digit n*10 ≤ 21*9^n := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [capTest_succ,Bool.and_eq_true,decide_eq_true_eq] at ht
    by_cases h : n=m
    · exact h ▸ ht.2
    exact ih ht.1 (by omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem eval_even :
    216267 * 36^160 ≤ weighted evenInt 36 160 * 100000 ∧
    weighted evenInt 36 160 * 100000 ≤ 216269 * 36^160 := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem eval_odd :
    23402 * 36^160 * 324 ≤ weighted oddInt 36 160 * 100000 ∧
    weighted oddInt 36 160 * 100000 ≤ 23404 * 36^160 * 324 := by decide +kernel

set_option maxRecDepth 5000 in
theorem eval_mass :
    weighted digit 9 160 * 10 ≤ 94 * 9^160 ∧ capTest 160 := by decide +kernel

end Reverse

end Kondo
