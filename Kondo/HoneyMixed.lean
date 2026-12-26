module

public import Kondo.ProbeApply
public import Kondo.ProbeSquare
public import Kondo.ProbeSpec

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

theorem standard {ε : ℝ} (p : Mild o J g u a) (hs : sparse J) (hk : 0 < k)
    (he : 0 < ε) (hω : State ω)
    (ht : ∀ U G f, Sample J η (stretch a k ε) U G f →
      test (H o J g u) o a ω (Arrows.source J η G) f ≤
        rate a * Arrows.cost J G + budget a k ε) :
    Slab.localMixed o J η (H o J g u) a k ε ω :=
  local_iff.mpr (fun U _ f h => square p hs hk he hω h (fun G => ht U G f))

end Probe

open Growth Probe

/-- The zero-temperature mixed infrared estimate, with additive error uniform
over all probes of fixed size, including ones with very distant endpoints. -/
theorem honey_mixed (g u a k ε : ℝ) (hg : 0 < g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (hk : 0 < k) (he : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω, Ground (H (ordering _) (honeyJ L) g u) ω →
      Slab.localMixed (ordering _) (honeyJ L) honeyColor (H (ordering _) (honeyJ L) g u) a k ε ω := by
  have hc : 0 < Probe.box a k := by unfold Probe.box Probe.rate; positivity
  have ht : 0 < stretch a k ε := by unfold stretch; positivity
  have hd : 0 < budget a k ε := by unfold budget; positivity
  obtain ⟨N,hN⟩ := honey_linear hg hu hb ha hl ht hd
  refine ⟨N,?_⟩
  intro L hL ω hw
  exact Probe.standard (honey_mild (ordering_injective _) hg.le hu hb ha hl)
    (fun i => (honey_sq i).le) hk he hw.1.1 (hN L hL ω hw)

end Kondo
