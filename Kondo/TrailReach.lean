module

public import Kondo.TrailScore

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

theorem footprint_reach (hj : ∀ i j, J i j = J j i) (r : Route V n)
    (h : score J i r ≠ 0) (he : j ∈ footprint i r) : (reach J ^ n) i j ≠ 0 := by
  induction n generalizing j with
  | zero =>
    have hji : j = i := mem_singleton.mp he
    simp [hji]
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      intro hz
      obtain ⟨hp,hl,hm⟩ := score_live h
      have hb : x.1 = x.2 ∨ J x.1 x.2 ≠ 0 := by
        by_contra! hn
        exact hl (by simp [load,hn])
      have hc : x.2 = x.1 ∨ J x.2 x.1 ≠ 0 := by
        rw [hj,eq_comm]; exact hb
      simp only [footprint_step,mem_insert] at he
      rcases he with rfl|rfl|he
      · rcases hm with hx|hx
        · exact ih p hp hx (reach_prev hz (.inl rfl))
        · exact ih p hp hx (reach_prev hz hc)
      · rcases hm with hx|hx
        · exact ih p hp hx (reach_prev hz hb)
        · exact ih p hp hx (reach_prev hz (.inl rfl))
      · exact ih p hp he (reach_prev hz (.inl rfl))

def ball (J : V → V → ℝ) (j : V) (n : ℕ) : Finset V :=
  univ.filter (fun i => (reach J ^ n) j i ≠ 0)

theorem ball_size (hw : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|) (hz : ∀ i, ∑ j, |J i j| ≤ 3)
    (j : V) (n : ℕ) : ((ball J j n).card : ℝ) ≤ 4^n := by
  have hh (i : V) : ∑ k, (reach J i k : ℝ) ≤ 4 := (reach_weight hw hz i).trans (by norm_num)
  refine le_trans ?_ (reach_rows (by norm_num) hh n j)
  calc
    _ = ∑ _i ∈ ball J j n, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ ball J j n, ((reach J ^ n) j i : ℝ) := by
      refine sum_le_sum fun i hi => ?_
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)

end Growth

end Kondo
