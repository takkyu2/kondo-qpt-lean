module

public import Kondo.ProbeSpin
public import Kondo.ProbeZone
public import Kondo.ProbeGain
public import Kondo.ProbeSweep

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

variable {z : V → ℝ} {ht : 0 ≤ t} {hf : t * ∑ i, |f i| ≤ 1} {hz : t * ∑ i, |z i| ≤ 1}
  {Y : Op V}

theorem digital : (device z t ht hz).fixes (device f t ht hf).C ∧
    (device z t ht hz).fixes (device f t ht hf).S := by
  have hd : Commute (M z) (device f t ht hf).C := (stays (spins f z)).1.symm
  exact ⟨stays hd,(stays (spins z f)).scale _⟩

theorem net_bound (hk : ∑ i, |f i| ≤ k) (htk : t*k ≤ 1)
    (hx : Cap X q) (hxy : Cap (X-Y) δ) (hy : Yᵀ = Y)
    (hD : Cap D d) (hd : Commute (M f) (A-D)) (hω : State ω) :
    t^2 * (2*ω (Y*M f) - dirichlet D ω (M f)) ≤
      ω ((device f t ht hf).net A (t • X)) + 2*t^4*(k^3*q+k^4*d) + 2*t^2*δ*k := by
  let G := device f t ht hf
  have hc : Cap (G.C - 1) (t^2*k^2) := device_cap hk htk
  have hu := gain_bound G hc rfl (cap_M hk) (M_trans _) hx hxy hy hω
  have hv := tax_bound G hc (B := M f) rfl hD hω
  rw [Gate.net,G.tax_of (stays hd),map_sub]
  linarith only [hu,hv]

end Probe

end Kondo
