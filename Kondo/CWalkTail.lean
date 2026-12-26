module

public import Kondo.CWalkPartial
public import Kondo.CubicBeta
public import Kondo.ReturnDecay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem wall_pair (n : ℕ) : (n:ℝ) * (wall n * wall (2*n)) ≤ 0.24 := by
  have h := wall_upper (2*n)
  push_cast at h
  have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (2*wall n - 3*wall (2*n)))
  linarith only [h,wall_upper n,he,sq_nonneg (wall n),sq_nonneg (wall (2*n))]

theorem term_bound (hn : 1 < n) :
    μ n * wall (2*n) ≤ 0.1 / ((n:ℝ)-1) - 0.1/n := by
  have h : 1 < (n:ℝ) := by exact_mod_cast hn
  have hb := Trinomial.back_upper (show 1 ≤ n by omega)
  have hp := wall_pos n
  have hr := wall_pos (2*n)
  rw [μ,mul_assoc]
  apply (mul_le_mul_of_nonneg_right hb (mul_nonneg hp.le hr.le)).trans
  have he := wall_pair n
  have hs : 0 < (n:ℝ)-1 := by linarith
  field_simp
  linarith only [he,mul_pos hp hr]

theorem value_tail (hn : 320 ≤ n) : value n ≤ value 320 + 0.1/319 - 0.1/((n:ℝ)-1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    have he : value (n+1) = value n + μ n * wall (2*n) := sum_range_succ _ _
    linarith only [he,ih,term_bound (show 1 < n by omega)]

theorem μ_cap (hn : 1 ≤ n) : μ n ≤ 1/(n:ℝ) := by
  have hw := wall_pos n
  have ht : wall n ≤ 1 := by
    nlinarith only [wall_le n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (wall n))]
  rw [μ]
  refine (mul_le_of_le_one_right (Trinomial.back_nn n) ht).trans ?_
  exact (Trinomial.back_upper hn).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end CWalk

end Kondo
