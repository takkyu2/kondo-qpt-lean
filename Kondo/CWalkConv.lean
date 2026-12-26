module

public import Kondo.CWalkSum
public import Kondo.RevConvolve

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

def diagValue (l : ℕ) := ∑ j ∈ range l, conv μ j * (wall (2*j)/(2*j+1:ℝ))

theorem conv_cap (hn : 1 ≤ n) :
    (n:ℝ)^2 * conv μ n * wall (2*n) ≤ 1.5 := by
  have ht (i : ℕ) (_hi : i ∈ range (n+1)) :
      (n:ℝ)^2 * (μ i*μ (n-i)) * wall (2*n) ≤ 5/18*(μ (n-i)+μ i) := by
    by_cases h : n ≤ 2*i
    · linarith only [mul_le_mul_of_nonneg_right (pair_cap hn h) (μ_pos (n-i)),μ_pos i]
    linarith only [mul_le_mul_of_nonneg_right (pair_cap hn (by omega : n ≤ 2*(n-i))) (μ_pos i),
      μ_pos (n-i)]
  have hd := sum_le_sum ht
  have hr : (∑ i ∈ range (n+1), μ (n-i)) = ∑ i ∈ range (n+1), μ i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect μ (n+1)
  rw [← Finset.sum_mul,← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,hr] at hd
  unfold conv
  linarith only [hd,μ_sum n,wall_pos (n+1)]

theorem conv_term (hn : 1 < n) :
    conv μ n * (wall (2*n)/(2*n+1:ℝ)) ≤ 1/((n:ℝ)-1)^2 - 1/(n:ℝ)^2 := by
  have hh : (1:ℝ) < n := by exact_mod_cast hn
  calc
    _ ≤ 1/(n:ℝ)^3 := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_right (conv_cap (by omega : 1 ≤ n))
        (Nat.cast_nonneg (α := ℝ) n),hh]
    _ ≤ _ := by
      have hp : 0 < (n:ℝ)-1 := by linarith
      field_simp
      nlinarith

theorem diag_tail (hn : 48 ≤ n) : diagValue n ≤ diagValue 48 + 1/47^2 - 1/((n:ℝ)-1)^2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ,add_sub_cancel_right]
    have he : diagValue (n+1) = diagValue n + conv μ n * (wall (2*n)/(2*n+1:ℝ)) :=
      sum_range_succ _ _
    linarith only [he,ih,conv_term (show 1 < n by omega)]

end CWalk

end Kondo
