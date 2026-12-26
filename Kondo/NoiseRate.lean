module

public import Kondo.NoiseDifferentiate

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick

variable {I J D V : Type} {C : I → I → ℝ} {G H : List I → ℝ}
  {p : J → I} {a : J → ℝ} {K : J → J → ℝ} {W : List J}
  {r s b m t : ℝ}

theorem pick_bound {F : J → List J → ℝ} (W : List J)
    (h : ∀ i (w : List J), w.length+1 = W.length → |F i w| ≤ m * (a i * price b t a w)) :
    |pick W F| ≤ m*rate b t a W := by
  induction W generalizing F m with
  | nil => simp [rate]
  | cons i W ih =>
    rw [pick_cons]
    have hh := ih (F := fun j w => F j (i::w)) (m := m*(b+t*a i)) (fun j w hw =>
      (h j (i::w) (by simp [hw])).trans_eq (by rw [price,weight_cons];ring))
    refine (abs_sub _ _).trans ((add_le_add (h i W rfl) hh).trans_eq ?_)
    change _ = m*(a i*price b t a W + (b+t*a i)*rate b t a W)
    ring

end Noise

end Kondo
