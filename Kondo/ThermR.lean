module

public import Kondo.EntropyQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V} {η : V → ℝ} {T : ℝ}

theorem rkky_thermal (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (canonical : Bool) :
    0 ≤ gibbs (H o J g u) T canonical (rkky K η) - minEnergy (rkky K η) ∧
    g^2 * (gibbs (H o J g u) T canonical (rkky K η) - minEnergy (rkky K η)) ≤
      2 * (p g - p 0) + T * (Fintype.card V * Real.log 8) := by
  obtain ⟨_,hw,_,hq⟩ := gibbs_bound o J η g u T ho hj hp hc hg hu ht canonical
  exact ⟨sub_nonneg.mpr (minEnergy_le _ hw),
    rkky_near o J K η g u ho hj hp hg hu U e hE p hr _ hw _ hq⟩

end Kondo
