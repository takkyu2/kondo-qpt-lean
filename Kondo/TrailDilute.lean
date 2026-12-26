module

public import Kondo.TrailUniform
public import Kondo.TrailGain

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

open Polymer
variable {f : V → ℝ}

def faint (f : V → ℝ) := ∀ i, |f i| ≤ 1/100

theorem classified (m : Mild o J g u a) (hf : faint f) (j : V) :
    ∑ x, (if j ∈ (system m).zone x then rate J a f x else 0) ≤ 1/25 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (coverage m j)
    (by norm_num : (0:ℝ) ≤ 1/100)).trans (by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  split
  · exact mul_le_mul_of_nonneg_right (hf _) (weight_nn _ m.pos.le _)
  · rw [mul_zero]

theorem point_max (m : Mild o J g u a) (hf : faint f) (x : Point V) : rate J a f x ≤ 1/3 := by
  let F := system m
  refine le_trans ?_ ((classified m hf (F.home x.1)).trans (by norm_num))
  have hn (y : Point V) (_ : y ∈ univ) :
      0 ≤ if F.home x.1 ∈ F.zone y then rate J a f y else 0 := by
    split
    · exact rate_nn _ m.pos.le _ _
    · exact le_rfl
  have h := single_le_sum hn (mem_univ x)
  rw [ite_eq_left (F.root x)] at h
  exact h

theorem local_gain (m : Mild o J g u a) (hf : faint f) (x : Point V) :
    3 * ∑ y ∈ (system m).mask x, rate J a f y ≤
      ((depth x.2.1:ℝ) + depth x.2.2 + 1)/4 := by
  have h := neighbor_sum (N := (system m).mask) (fun _ _ h => (system m).mem_mask.mp h)
    (rate_nn J m.pos.le f) (classified m hf) x
  have hi : ((system m).zone x).card ≤
      (2 * depth x.2.1 + 1) + (2 * depth x.2.2 + 1) :=
    (card_union_le _ _).trans (Nat.add_le_add (extent_size _ _) (extent_size _ _))
  have hg := Nat.cast_le (α := ℝ) |>.mpr hi
  push_cast at hg
  linarith [Nat.cast_nonneg (α := ℝ) (depth x.2.1),Nat.cast_nonneg (α := ℝ) (depth x.2.2)]

theorem dilute (m : Mild o J g u a) (hf : faint f) :
    Dilute (system m).mask ((system m).charge ((1/4:ℝ) • strengths f)) (rate J a f) := by
  refine ⟨(system m).charge_nn _,rate_nn _ m.pos.le _ ,point_max m hf,fun x => ?_⟩
  rw [Cloud.charge,strength_abs]
  exact gain_step (abs_nonneg _) (amount_nn J m.pos.le x.1.1 x.2.1)
    (amount_nn J m.pos.le x.1.1 x.2.2) (local_gain m hf x)

end Growth

end Kondo
