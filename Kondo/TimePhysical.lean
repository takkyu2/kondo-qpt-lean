module

public import Kondo.TimeSingle
public import Kondo.TimeSeam

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

open Pulse

theorem center_price (o : V → ℕ) (hM : Mᵀ = M) (ha : 0 < a)
    {D : Type} [Fintype D] [DecidableEq D]
    (F : Cloud (Label V) D V) (hF : total F.path = moving (-M) (leg o) (a/2))
    {q : Branch (Label V) D → ℝ} (f : V → ℝ)
    (d : Dilute F.mask (F.charge ((1/4:ℝ) • strengths f)) q)
    {k : ℝ} (hk : penalty F.mask q univ ≤ k) :
    Below (exp (plane M o a f)) (Real.exp k • slabCenter o M a f) := by
  have h := F.price (ordering_injective _) _ d hk
  rw [hF,moving_plane hM o ha f] at h
  rw [slab_assemble o M ha]
  exact h

end Polymer

end Kondo
