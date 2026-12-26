module

public import Kondo.SectorTile
public import Kondo.SectorTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Sectors

open Fold Choi Thermo

variable {V S E : Type} [Fintype V] [Fintype S] [Fintype E] [DecidableEq S] [DecidableEq E]
  {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {u T : ℝ}

theorem on_electrons (ho : Function.Injective o) (hp : bipartite J η) (u : ℝ) :
    ∃ X, iso (relabel o hp.1) (H o J 0 u) = east (Bits V) (Electron V) X := by
  let s : Bits V := fun _ => false
  apply east_of_tile s (s,s)
  intro x y
  obtain ⟨v,rfl⟩ := (relabel o hp.1).surjective x
  obtain ⟨w,rfl⟩ := (relabel o hp.1).surjective y
  obtain ⟨z,hz⟩ := (relabel o hp.1).surjective
    (tile s (s,s) (relabel o hp.1 v) (relabel o hp.1 w))
  rw [← hz,iso_apply,iso_apply]
  apply (tile_match o hp.1 _ _ _ _ _).mpr
  have hh := (tile_match o hp.1 s (s,s) v w z).mp hz
  rw [wave_H ho hp,hh,freeze_action,← wave_H ho hp]

theorem on_spins (hp : ∀ i, η i*η i = 1) (hb : ActsSpin o η B) :
    ∃ X, iso (relabel o hp) B = west (Bits V) (Electron V) X := by
  let s : Bits V := fun _ => false
  apply west_of_tile s (s,s)
  intro x y
  obtain ⟨v,rfl⟩ := (relabel o hp).surjective x
  obtain ⟨w,rfl⟩ := (relabel o hp).surjective y
  obtain ⟨z,hz⟩ := (relabel o hp).surjective
    (tile s (s,s) (relabel o hp v) (relabel o hp w))
  rw [← hz,iso_apply,iso_apply]
  apply (tile_match o hp _ _ _ _ _).mpr
  exact hb s s s v w z ((tile_match o hp s (s,s) v w z).mp hz)

theorem factor (ho : Function.Injective o) (hp : bipartite J η) (u : ℝ)
    (hb : ActsSpin o η B) (T : ℝ) :
    trace (heat (H o J 0 u+B) T) * trace (1 : Op V) =
      trace (heat (H o J 0 u) T)*trace (heat B T) := by
  obtain ⟨X,hx⟩ := on_electrons ho hp u
  obtain ⟨Y,hy⟩ := on_spins hp.1 hb
  exact transfer (relabel o hp.1) hx hy T

end Sectors

end Kondo
