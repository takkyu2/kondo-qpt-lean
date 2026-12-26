module

public import Kondo.CeilVisits
public import Kondo.CeilVisitInv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {X V : Type} [Fintype X] [Fintype V] {π : X → V} {H K : Matrix X X ℝ}
   {D : Matrix V V ℝ} {j h δ β r : ℝ}

theorem row_pin (π : X → V) (hn : ∀ i l, 0 ≤ D i l)
    (hr : ∀ i, ∑ l, D i l ≤ 2)
    (hb : 0 ≤ β) (hp : ∀ x i, ∑ y ∈ slots π i, H x y ≤ β) (x : X) (i : V) :
    ∑ y, H x y * D i (π y) ≤ 2*β := by
  rw [← sum_slots π]
  calc
    _ = ∑ l, D i l * ∑ y ∈ slots π l, H x y := by
      refine sum_congr rfl fun l _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun y hy => by rw [(mem_slots _).mp hy,mul_comm]
    _ ≤ (∑ l, D i l)*β := by
      rw [Finset.sum_mul]
      exact sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hp x l) (hn i l)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hr i) hb

end Gas

end Kondo
