module

public import Kondo.RevSums
public import Kondo.RevSeriesUpper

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

theorem acc_upper (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    acc N n ≤ 2.69142 := by
  linarith only [(sum_bounds hn hv hw).2,wall_pos n]

theorem acc_lower (hn : 10000000 ≤ n) (hv : n ≤ N) :
    2.6864 ≤ acc N n := by
  have hh := (sum_bounds (by omega : 160 ≤ n) hv (by omega)).1
  have ht : (10000000:ℝ) ≤ n := by exact_mod_cast hn
  have hu : wall n ≤ 0.00032 := by
    nlinarith only [wall_le n,mul_le_mul_of_nonneg_right ht (sq_nonneg (wall n))]
  linarith only [hh,hu]

theorem mom_le_one (N : ℕ) [NeZero N] (n : ℕ) : mom N n ≤ 1 := by
  apply le_trans _ (mom_zero N).le
  refine div_le_div_of_nonneg_right (sum_le_sum (fun k _ => ?_)) (by positivity)
  rw [pow_zero]
  exact pow_le_one₀ (rev_bounds k).1 (rev_bounds k).2

theorem mom_small (hn : 160 ≤ n) (hv : n < N) (hw : 161 < N) : mom N n ≤ 0.011 := by
  have hl : (160:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith only [(index_bounds hn hv hw).2,mul_le_mul_of_nonneg_right hl (mom_nn N n)]

theorem mom_sum (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    (∑ i ∈ range n, mom N i) ≤ 160 + 0.011*n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hh := sum_le_sum (s := range 160) (fun k _ => mom_le_one N k)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at hh
    push_cast at hh ⊢
    linarith
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [ih (by omega),mom_small hn hv hw]

theorem poly_cap (hn : n = 10000000) (hv : n ≤ N) (s : ℝ) :
    poly N n s ≤ 12240 := by
  have hh := mom_sum (by omega : 160 ≤ n) hv (by omega)
  have hu (i : ℕ) : mom N i*w i s ≤ mom N i*(1/9) := by
    apply mul_le_mul_of_nonneg_left _ (mom_nn _ _)
    exact (w_bound _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith))
  refine (sum_le_sum fun k _ => hu k).trans ?_
  rw [← Finset.sum_mul]
  rw [hn] at hh ⊢
  push_cast at hh
  linarith only [hh]

end Reverse

end Kondo
