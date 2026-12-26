module

public import Kondo.TrailScore
public import Kondo.TrailLoad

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

theorem score_level (hj : ∀ i j, J i j = J j i) (hz : ∀ i, ∑ j, |J i j| ≤ 3)
    (i : V) (r : Route V n) :
    ∑ x : V × V, score J i (extend x r) ≤ 16 * (n+1:ℝ) * score J i r := by
  simp only [score_step,← Finset.sum_mul,← Finset.mul_sum]
  by_cases hc : score J i r = 0
  · simp [hc]
  apply mul_le_mul_of_nonneg_right _ (score_nn _ _ _)
  refine (mul_le_mul_of_nonneg_left (load_step J hj hz (footprint i r))
    (show (0:ℝ) ≤ 2 by norm_num)).trans ?_
  have hh := Nat.cast_le (α := ℝ) |>.mpr (score_size hc)
  push_cast at hh
  linarith

theorem score_sum (hj : ∀ i j, J i j = J j i) (hz : ∀ i, ∑ j, |J i j| ≤ 3)
    (i : V) (n : ℕ) :
    ∑ r : Route V n, score J i r ≤ (n.factorial : ℝ) * 16^n := by
  induction n with
  | zero => rw [Fintype.sum_unique]; simp
  | succ n ih =>
    rw [route_sum]
    refine (sum_le_sum (fun r _ => score_level hj hz i r)).trans ?_
    rw [← Finset.mul_sum,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    exact (mul_le_mul_of_nonneg_left ih (by positivity : (0:ℝ) ≤ 16*(n+1:ℝ))).trans_eq (by ring)

end Growth

end Kondo
