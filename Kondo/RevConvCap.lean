module

public import Kondo.RevCheck
public import Kondo.RevLimit
public import Kondo.RevConvolve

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

theorem all_cap (hn : n < N) (hw : 161 < N) : (n+1:ℝ)*mom N n ≤ 2.1 := by
  by_cases hl : 160 ≤ n
  · exact (index_bounds hl hn hw).2.trans (by norm_num)
  have ht := capTest_at eval_mass.2 (by omega : n < 160)
  have hu : (n+1:ℝ)*digit n*10 ≤ 21*9^n := by exact_mod_cast ht
  rw [exact_moment check_160 (by omega : n ≤ 160+1) hn,← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  linarith only [hu]

theorem cap_sum (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    (∑ k ∈ range n, mom N k) ≤ 0.06*n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have he : (∑ k ∈ range 160, mom N k) = weighted digit 9 160/(9:ℝ)^160 := by
      have he := weighted_sum digit (by norm_num : 0 < 9) 160
      simp only [Nat.cast_ofNat] at he
      rw [he]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      exact exact_moment check_160 (by omega) (by omega)
    have hu : (weighted digit 9 160:ℝ) * 10 ≤ 94 * 9^160 := by exact_mod_cast eval_mass.1
    rw [he,div_le_iff₀ (by positivity)]
    generalize weighted digit 9 160 = a at *
    push_cast
    linarith only [hu]
  | succ n hn ih =>
    rw [sum_range_succ,Nat.cast_add,Nat.cast_one]
    linarith only [ih (by omega),mom_small hn hv hw]

end Reverse

end Kondo
