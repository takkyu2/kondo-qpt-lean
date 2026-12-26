module

public import Kondo.TrailTwin
public import Kondo.TrailCharge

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

theorem coverage (m : Mild o J g u a) (j : V) :
    ∑ x : Point V, (if j ∈ (system m).zone x then weight J a x else 0) ≤ 4 := by
  rw [Fintype.sum_prod_type]
  change (∑ l : Label V, ∑ p, if j ∈ region l.1 p then factor J a l.1 p else 0) ≤ _
  rw [label_sum (fun i => ∑ p, if j ∈ region i p then factor J a i p else 0)]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ)
    (fun i _ => incidence m j i)) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (touch_sum m j) (by norm_num)) (by norm_num)).trans ?_
  norm_num

theorem outgoing (m : Mild o J g u a) (f : V → ℝ) :
    (∑ x : Point V, (f x.1.1)^2 * weight J a x * ((system m).zone x).card) ≤
      4 * ∑ i, (f i)^2 := by
  rw [Fintype.sum_prod_type]
  change (∑ l : Label V, ∑ p, (f l.1)^2 * factor J a l.1 p * (region l.1 p).card) ≤ _
  rw [label_sum (fun i => ∑ p, (f i)^2 * factor J a i p * (region i p).card)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_of_le_one_right (sq_nonneg _) (expense m i)

theorem near (m : Mild o J g u a) (x : Point V) :
    (∑ y ∈ (system m).mask x, weight J a y) ≤ 4 * ((system m).zone x).card :=
  neighbor_sum (fun _ _ h => (system m).mem_mask.mp h)
    (weight_nn J m.pos.le) (coverage m) x

theorem square_price (m : Mild o J g u a) (f : V → ℝ) :
    penalty (system m).mask (rate J a f) univ ≤ 16 * ∑ i, (f i)^2 := by
  have hs (x y : Point V) : y ∈ (system m).mask x ↔ x ∈ (system m).mask y := by
    rw [(system m).mem_mask,(system m).mem_mask,disjoint_comm]
  refine (penalty_am (weight_nn J m.pos.le) hs (fun x => f x.1.1)).trans ?_
  refine le_trans (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (near m x) (mul_nonneg (sq_nonneg (f x.1.1))
      (weight_nn J m.pos.le x))) ?_
  have ho := mul_le_mul_of_nonneg_left (outgoing m f) (by norm_num : (0:ℝ) ≤ 4)
  rw [Finset.mul_sum,← mul_assoc,show (4:ℝ)*4=16 by norm_num] at ho
  refine le_trans (le_of_eq ?_) ho
  exact sum_congr rfl fun x _ => by ring

end Growth

end Kondo
