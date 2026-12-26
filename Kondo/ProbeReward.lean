module

public import Kondo.ProbeHeat
public import Kondo.ProbeDevice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Probe

open Kondo.Flow Polymer

variable {V I : Type} [Fintype V] {A B C D S X P H' : Op V}
  {a b t d k q : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

open Growth
variable {o : V → ℕ} {J : V → V → ℝ} {η f : V → ℝ} {i j : V}
  {g u δ : ℝ} {n m : ℕ} {R U : Finset V}

variable {ht : 0 ≤ t} {hf : t * ∑ i, |f i| ≤ 1} {Y : Op V}

def overhead (t k q d δ : ℝ) := 2*t^4*(k^3*q+k^4*d) + 2*t^2*δ*k

theorem reward (p : Mild o J g u a) (hk : ∑ i, |f i| ≤ k) (htk : t*k ≤ 1)
    (hu : supported U f) (hd : (U.card:ℝ) ≤ d)
    (hx : Cap X q) (hxy : Cap (X-Y) δ) (hy : Yᵀ = Y)
    (hω : State ω) (b : ℝ) :
    t^2 * (2*ω (Y*M f) - a*dirichlet (H o J g u) ω (M f)) ≤
      ω ((device f t ht hf).net (b • 1 + a • H o J g u) (t • X)) + overhead t k q d δ := by
  have hm : Cap (a • zone g u U) d := by
    refine ((region_cap p U).scale a).mono ?_
    rw [abs_of_pos p.pos]
    exact (mul_le_of_le_one_left (by positivity) (by linarith [p.small] : a ≤ 1)).trans hd
  have h := net_bound (ht := ht) (hf := hf) hk htk hx hxy hy hm (heat_fixed hu o J g u a b) hω
  rwa [local_cost hu o J g u,add_assoc] at h

end Probe

end Kondo
