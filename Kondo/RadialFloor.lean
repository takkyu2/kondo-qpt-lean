module

public import Kondo.RadialIntegral
public import Kondo.RevExact

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


def test : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun n a => a && (decide (n < 6) || decide (164*9^n ≤ n*digit n*100)))

theorem test_succ (n : ℕ) : test (n+1) =
    (test n && (decide (n < 6) || decide (164*9^n ≤ n*digit n*100))) := rfl

theorem test_at (ht : test m) (hn : n < m) (hp : 6 ≤ n) :
    164*9^n ≤ n*digit n*100 := by
  induction m with
  | zero => omega
  | succ m ih =>
    simp only [test_succ,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ht
    by_cases h : n=m
    · subst m; exact ht.2.resolve_left (by omega)
    exact ih ht.1 (by omega)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem tested : test 160 := by decide +kernel

theorem val_bound (hn : 6 ≤ n) (hv : n < N) (hw : 161 < N) :
    1.64 ≤ n*mom N n := by
  by_cases ht : 160 ≤ n
  · linarith only [(after ht hv hw).1,mom_nn N n]
  have he : (164:ℝ)*9^n ≤ (n:ℝ)*digit n*100 := by
    exact_mod_cast test_at tested (by omega : n < 160) hn
  rw [exact_moment check_160 (by omega : n ≤ 160+1) hv,← mul_div_assoc]
  exact (le_div_iff₀ (by positivity)).mpr (by linarith only [he])

end Radial

end Kondo
