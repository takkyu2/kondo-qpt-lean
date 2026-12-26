module

public import Kondo.TrailCount

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

theorem sum_order (hj : ∀ i j, J i j = J j i) (hz : ∀ i, ∑ j, |J i j| ≤ 3)
    (ha : 0 ≤ a) (ha' : a ≤ 1/256) (i : V) (n : ℕ) :
    (∑ r : Route V n, ((a/2)^n / (n.factorial:ℝ)) * score J i r) ≤ (1/30:ℝ)^n := by
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (score_sum hj hz i n) (by positivity)).trans ?_
  calc
    _ = (a/2*16)^n := by
      have : 0 < (n.factorial:ℝ) := by positivity
      rw [mul_pow]
      field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) n

theorem power_size (n : ℕ) : 2*n+1 ≤ 4^n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

theorem geo_end {r : ℝ} (hr : 0 ≤ r) (h : r < 1) (m : ℕ) :
    r^m + (∑ i : Fin m, r^i.val) ≤ (1-r)⁻¹ := by
  rw [Fin.sum_univ_eq_sum_range (fun i => r^i),add_comm,← sum_range_succ]
  exact (sum_le_hasSum _ (fun i _ => pow_nonneg hr i) (hasSum_geometric_of_lt_one hr h))

end Growth

end Kondo
