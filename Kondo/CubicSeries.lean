module

public import Kondo.CubicMean

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

open Reverse

theorem walk_piece (k : Cube m) (n : ℕ) :
    walk k^n * (Q k)⁻¹ ≤ walk k^n/4 + walk k^(n+1) * (Q k)⁻¹ := by
  by_cases hk : k = 0
  · simp [hk,qaxis]
  have hq := Q_pos hk
  rw [← sub_le_iff_le_add,← sub_mul,pow_succ,← mul_one_sub,
    ← div_eq_mul_inv,div_le_iff₀ hq]
  linarith only [mul_le_mul_of_nonneg_left (walk_gap k) (pow_nonneg (walk_bound k).1 n)]

def tail (m n : ℕ) := τ (fun k : Cube m => walk k^n*(Q k)⁻¹)

theorem tail_next (hn : 1000 ≤ n) (hl : n < 4*m+6) :
    tail m n ≤ 0.167*(wall n-wall (n+1)) + tail m (n+1) := by
  have h := sum_le_sum (s := univ) fun k _ => walk_piece (m := m) k n
  rw [sum_add_distrib,← sum_div] at h
  have he := div_le_div_of_nonneg_right h (volume m).le
  rw [add_div,div_right_comm _ 4] at he
  have hm := mean_walk hl
  unfold τ at hm
  rw [hm] at he
  exact he.trans (add_le_add_left (by linarith only [wall_tail n hn]) _)

theorem tail_start (hn : 1000 ≤ n) (hm : n ≤ m) :
    tail m n ≤ 0.167*(wall n-wall m) + tail m m := by
  suffices h : ∀ j, n ≤ j → j ≤ m →
      tail m n ≤ 0.167*(wall n-wall j) + tail m j from h m hm le_rfl
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => intro; simp
  | succ j hj ih =>
    intro h
    linarith only [ih (by omega),tail_next (m := m) (hn.trans hj) (by omega)]

end Cubic

end Kondo
