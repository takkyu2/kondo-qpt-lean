module

public import Kondo.TrailData
public import Kondo.TrailWeight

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

theorem hit_level (m : Mild o J g u a) (j : V) (n : ℕ) :
    (∑ i, ∑ r : Route V n,
      if j ∈ footprint i r then 2^n * (((a/2)^n / (n.factorial:ℝ)) * score J i r) else 0)
      ≤ (4/15:ℝ)^n := by
  let f := fun i => ∑ r : Route V n, if j ∈ footprint i r then
    2^n * (((a/2)^n / (n.factorial:ℝ)) * score J i r) else 0
  change ∑ i, f i ≤ _
  have hs : ∑ i, f i = ∑ i ∈ ball J j n, f i := by
    symm
    refine sum_subset (subset_univ _) (fun i _ hi => sum_eq_zero ?_)
    intro r _
    have hh (hj : j ∈ footprint i r) : score J i r = 0 := by
      by_contra hn
      exact hi (mem_filter.mpr ⟨mem_univ _,by
        rw [reach_sym m.sym n j i]; exact footprint_reach m.sym r hn hj⟩)
    split
    · rename_i hj; simp [hh hj]
    · rfl
  rw [hs]
  calc
    _ ≤ ∑ _i ∈ ball J j n, (1/15:ℝ)^n := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left
        (sum_order m.sym m.row m.pos.le m.small i n) (by positivity : (0:ℝ) ≤ 2^n)).trans_eq ?_)
      · rw [Finset.mul_sum]
        refine sum_le_sum fun r _ => ?_
        split
        · exact le_rfl
        · have := score_nn J i r
          have := m.pos
          positivity
      rw [← mul_pow]; norm_num
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (ball_size m.unit m.row _ _) (by positivity)).trans_eq
        (by rw [← mul_pow]; norm_num)

end Growth

end Kondo
