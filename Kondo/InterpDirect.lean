module

public import Kondo.Admissible
public import Kondo.ThermoGibbs

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem direct {ρ m k : ℝ} (L : Levels (H o J s u + B)) (h0 : Extra o η B a)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hb : 0 ≤ b) (hd : 0 < d)
    (hE : FreeModes J U e) (hc : ForceChoice U e s u a b ρ m k)
    (ht : 0 ≤ T) (htd : T ≤ d/2) (hbt : 2*b*T ≤ 1) :
    Direct (L.equilibrium T) J η s u d m k (bandLoss U e b ρ m) := by
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have hr (x y : ℝ) (h : LineBound L (L.eqm T) o s u x y) :
      Direct (L.equilibrium T) J η s u d x y (bandLoss U e b ρ x) :=
    L.direct E ρ ho hj hp ((H_eom ho).extend B h0.idle) (h0.plus _ _ _)
      (h0.charge ho hj hp s u) hs hu ht hd htd hb hbt h
  have hw := aux_crude L T ho h0 hs hu
  apply hr
  rcases hc with h|⟨h1,h2,h3⟩
  · exact hw.raise h.1 h.2
  exact (aux_sharp L T ho h0 hs hu (hr _ _ hw) h1).raise h2 h3

end Interpolate

end Kondo
