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

variable {z : V → ℝ} {ht : 0 ≤ t} {hf : t * ∑ i, |f i| ≤ 1} {hz : t * ∑ i, |z i| ≤ 1}

theorem separated (h : supported U f) (h' : supported R z) (hd : Disjoint R U)
    (hx : Commute (M z) X) (o : V → ℕ) (J : V → V → ℝ) (g u a b : ℝ) :
    (device z t ht hz).fixes (t • X) ∧
      (device z t ht hz).fixes ((device f t ht hf).net (b • 1 + a • H o J g u) (t • X)) := by
  have he : (device z t ht hz).fixes (t • X) := (stays hx).scale _
  obtain ⟨hc,hs⟩ := digital (hz := hz) (hf := hf) (ht := ht)
  exact ⟨he,Gate.fixes.net hc hs ((stays (region_comm h' hd g u)).scale _) he
    (stays (heat_fixed h o J g u a b))⟩

end Probe

end Kondo
