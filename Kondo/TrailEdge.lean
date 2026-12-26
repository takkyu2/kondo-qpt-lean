module

public import Kondo.TrailHeat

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

def variation (J K : V → V → ℝ) := ∑ i, ∑ j, |J i j - K i j|

theorem variation_nn (J K : V → V → ℝ) : 0 ≤ variation J K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

theorem variation_le (m : Mild o J g u a) (m' : Mild o K g u a) (S : Finset V)
    (hs : ∀ i ∉ S, ∀ j ∉ S, J i j = K i j) :
    variation J K ≤ 12 * S.card := by
  let w := fun i j => if i ∈ S then |J i j| + |K i j| else 0
  have hw (i j) : |J i j - K i j| ≤ w i j + w j i := by
    unfold w
    rw [m.sym j i,m'.sym j i]
    by_cases hi : i ∈ S
    · rw [ite_eq_left hi]
      exact (abs_sub _ _).trans (le_add_of_nonneg_right (by split <;> positivity))
    rw [ite_eq_right hi,zero_add]
    split
    · exact abs_sub _ _
    · rename_i hj; rw [hs i hi j hj,sub_self,abs_zero]
  have hz : ∑ i, ∑ j, w i j ≤ 6 * S.card := by
    calc
      _ ≤ ∑ i, (if i ∈ S then (6:ℝ) else 0) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S
        · simp only [w,ite_eq_left hi,sum_add_distrib]
          linarith [m.row i,m'.row i]
        simp [w,hi]
      _ = _ := by rw [sum_ite_mem univ S (fun _ => (6:ℝ)),univ_inter,sum_const,
        nsmul_eq_mul,mul_comm]
  unfold variation
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hw i j).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun i j => w j i)]
  linarith

theorem delta_motion (m : Mild o J g u a) (K : V → V → ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) (a/2)) :
    Cap (Slab.motion (H o J g u) (H o J g u - H o K g u) s) (8 * variation J K) := by
  have he : H o J g u - H o K g u =
      ∑ i, ∑ j, (J i j - K i j) • link o i j := by
    simp only [H,kinetic_link,sub_smul,sum_sub_distrib,add_sub_add_right_eq_sub]
  rw [he,variation]
  simp only [motion_sum,motion_scale,Finset.mul_sum]
  refine Cap.sum univ fun i _ => Cap.sum univ fun j _ => ?_
  rw [mul_comm]
  exact (link_motion m hs i j).scale _

end Growth

end Kondo
