module

public import Kondo.CWalkTail
public import Kondo.RevWeight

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

theorem μ_diff (hn : 1 ≤ n) : μ n ≤ (5/3)*(wall n-wall (n+1)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [μ,wall_half]
  apply (mul_le_mul_of_nonneg_right (Trinomial.back_upper hn) (wall_pos n).le).trans
  field_simp
  nlinarith [wall_pos n]

theorem μ_sum (n : ℕ) : (∑ k ∈ range (n+1), μ k) ≤ 8/3 - 5/3 * wall (n+1) := by
  induction n with
  | zero =>
    norm_num [μ,Trinomial.back,Trinomial.loops,Trinomial.paths,Trinomial.bin,wall_formula,cb_succ,cb_zero]
  | succ n ih =>
    rw [sum_range_succ]
    linarith only [ih,μ_diff (show 1 ≤ n+1 by omega)]

theorem pair_cap (hn : 1 ≤ n) (hi : n ≤ 2*i) :
    (n:ℝ)^2 * μ i * wall (2*n) ≤ 5/18 := by
  have hp : 1 ≤ i := by omega
  have hc : (n:ℝ) ≤ 2*i := by exact_mod_cast hi
  have hw : (n:ℝ) * (wall i * wall (2*n)) ≤ 1/3 := by
    have h := wall_upper (2*n)
    push_cast at h
    have he := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (wall i - 2*wall (2*n)))
    linarith only [h,wall_upper i,he,sq_nonneg (wall i),sq_nonneg (wall (2*n)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg (wall i))]
  have hz : (n:ℝ) * Trinomial.back i ≤ 5/6 := by
    apply (mul_le_mul_of_nonneg_left (Trinomial.back_upper hp) (by positivity : (0:ℝ) ≤ n)).trans
    field_simp
    linarith
  have ht := mul_le_mul hz hw (by have := wall_pos i; have := wall_pos (2*n); positivity)
    (by norm_num)
  rw [μ]
  linarith only [ht]

end CWalk

end Kondo
