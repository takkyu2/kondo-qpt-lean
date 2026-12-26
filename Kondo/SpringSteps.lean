module

public import Kondo.SpringGain

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {h : ℝ}

def diff (N : ℕ) [NeZero N] (h : ℝ) (n : ℕ) :=
  coeff h n*((3/2)*mom N (n+1)) - 2.46*(wall (n+1)*Radial.rate h^(n+1))

theorem first_step (h : ℝ) (n : ℕ) (N : ℕ) [NeZero N] :
    wall (n+1)*Radial.rate h^n * (1.5*(((n+1:ℕ):ℝ)*mom N (n+1))-2.46) ≤ diff N h n := by
  have ht := mul_le_of_le_one_right (mul_nonneg (wall_pos (n+1)).le
    (pow_nonneg (rate_pos h).le n)) (rate_le h)
  rw [diff,coeff,pow_succ]
  push_cast
  linarith only [ht]

theorem later (hv : n+1<N) (hw : 161<N) (hn : 5 ≤ n) (ha : 0.978 ≤ Radial.rate h) :
    gain N (n+1) ≤ diff N h n := by
  apply le_trans _ (first_step _ _ _)
  have hx := val_bound (by omega : 6 ≤ n+1) hv hw
  apply mul_le_mul_of_nonneg_right _ (by linarith only [hx])
  apply mul_le_mul_of_nonneg_left _ (wall_pos _).le
  exact le_trans (pow_le_pow_left₀ (by norm_num) ha _)
    (pow_le_pow_of_le_one (rate_pos _).le (rate_le _) (by omega))

theorem loss5 (hw : 161<N) (h : ℝ) : -1.33 ≤ ∑ n ∈ range 5, diff N h n := by
  let f (n : ℕ) := wall (n+1)*(1.5*(((n+1:ℕ):ℝ)*(digit (n+1)/(9:ℝ)^(n+1)))-2.46)
  have hx : -1.33 ≤ ∑ n ∈ range 5, f n := by
    norm_num [sum_range_succ,f,wall_succ,wall_zero,digit,pair_succ,pair_zero,Reverse.step]
  apply hx.trans
  refine sum_le_sum fun n hn => le_trans ?_ (first_step _ _ _)
  rw [mem_range] at hn
  rw [exact_moment check_160 (by omega : n+1 ≤ 160+1) (by omega),mul_right_comm]
  change f n ≤ f n*Radial.rate h^n
  have hf : f n ≤ 0 := by
    interval_cases n <;> norm_num [f,wall_succ,wall_zero,digit,pair_succ,pair_zero,Reverse.step]
  have he := mul_le_mul_of_nonpos_left (pow_le_one₀ (rate_pos h).le (rate_le h) (n := n)) hf
  simpa using he

end Spring

end Kondo
