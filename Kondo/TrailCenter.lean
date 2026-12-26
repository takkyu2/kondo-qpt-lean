module

public import Kondo.TrailDilute
public import Kondo.QuadSlab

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

theorem uniform_center (m : Mild o J g u a) (hf : faint f) :
    Below (exp (plane (H o J g u) o a f))
      (Real.exp (16 * ∑ i, (f i)^2) • slabCenter o (H o J g u) a f) :=
  center_price o (H_trans o J g u m.sym) m.pos (system m) (profile_sum _ m.sym _ _ _) _
    (dilute m hf) (square_price m f)

theorem positive_center (m : Mild o J g u a) (hf : faint f) :
    0 < minEnergy (slabCenter o (H o J g u) a f) := by
  have h := (system m).positive (ordering_injective _) (dilute m hf)
  rw [slab_assemble o _ m.pos]
  change 0 < minEnergy (assemble _ (Polymer.total (profile o J g u a)) _) at h
  rwa [profile_sum o m.sym] at h

theorem static (m : Mild o J g u a) (hf : faint f) {b : ℝ}
    (h : Below (slabStep o (H o J g u) a f) (Real.exp b • 1))
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) :
    ω (plane (H o J g u) o a f) ≤ 16 * (∑ i, (f i)^2) + b + a * ω (H o J g u) :=
  static_slab o f (H_trans _ _ _ _ m.sym) (plane_symm _ (H_trans _ _ _ _ m.sym) m.pos _)
    (uniform_center m hf) h hω

end Growth

end Kondo
