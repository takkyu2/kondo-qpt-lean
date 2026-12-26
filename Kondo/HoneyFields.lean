module

public import Kondo.ShieldPrice
public import Kondo.ShieldStatic

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Growth

/-- Static Gaussian bound on the physical honeycomb torus, with a threshold
independent of the choice of the state, potential and CAR ordering. -/
theorem honey_fields (g u a ε : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1)
    (ha : 0 < a) (hl : a ≤ 1/256) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ o : Honey n → ℕ, Function.Injective o →
      Slab.fields o (honeyJ n) honeyColor g u a ε := by
  obtain ⟨N,hN⟩ := collar_bound a ε
  refine ⟨N,?_⟩
  intro n hn o ho
  obtain ⟨h3,hc⟩ := hN n hn
  have hr : n+3 = 4*((n-3)/4)+6+(n-3)%4 := by omega
  have p := honey_mild ho hg hu hb ha hl
  exact static_fields p (honey_bip n) (fun i => (honey_sq i).le)
    (fun _ hf => price_small hr (by omega) p he hf hc)

end Kondo
