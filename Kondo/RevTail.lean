module

public import Kondo.RevConvCap
public import Kondo.RevSquare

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

theorem conv_le (hn : 160 ≤ n) (hv : n < N) (h0 : 161 < N) :
    conv (mom N) n ≤ 0.252 := by
  have ht (i : ℕ) (hi : i ∈ range (n+1)) :
      (n+2:ℝ) * (mom N i*mom N (n-i)) ≤
        2.1*(mom N (n-i)+mom N i) := by
    rw [Finset.mem_range] at hi
    have hl := mul_le_mul_of_nonneg_right (all_cap (by omega : i < N) h0) (mom_nn N (n-i))
    have hu := mul_le_mul_of_nonneg_right (all_cap (by omega : n-i < N) h0) (mom_nn N i)
    rw [Nat.cast_sub (by omega)] at hu
    linarith only [hl,hu]
  have hd := sum_le_sum ht
  have hr : (∑ i ∈ range (n+1), mom N (n-i)) = ∑ i ∈ range (n+1), mom N i := by
    simpa only [Nat.add_sub_cancel] using sum_range_reflect (mom N) (n+1)
  rw [← Finset.mul_sum,← Finset.mul_sum,sum_add_distrib,hr] at hd
  have hq := cap_sum (by omega : 160 ≤ n+1) hv h0
  push_cast at hq
  unfold conv
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n+2:ℝ))
  linarith only [hd,hq]

theorem even_tail (hn : 160 ≤ m) (hv : m ≤ N) (hw : 161 < N) :
    evenSum N m + 0.504*wall m ≤ evenSum N 160 + 0.504*wall 160 := by
  induction m, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    have ht := mul_le_mul_of_nonneg_right (conv_le hm hv hw)
      (show 0 ≤ wall m/(m+1:ℝ) by have := wall_pos m; positivity)
    rw [wall_step] at ht
    rw [show evenSum N (m+1) = evenSum N m + conv (mom N) m * (wall m/(m+1:ℝ)) from
      sum_range_succ _ _,wall_step]
    linarith only [ht,ih (by omega)]

end Reverse

end Kondo
