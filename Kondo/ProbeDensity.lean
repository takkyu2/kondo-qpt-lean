module

public import Kondo.ProbeZone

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

variable [Fintype I] {W : I → Finset V}

def spaced (W : I → Finset V) (s : Finset I) :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (W i) (W j)

omit [Fintype V] in
theorem spread (W : I → Finset V) :
    ∃ s, spaced W s ∧ ∀ j, j ∈ s ∨ ∃ i ∈ s, ¬Disjoint (W i) (W j) := by
  let Z := (univ : Finset I).powerset.filter (spaced W)
  have hz : ∅ ∈ Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [spaced]⟩
  obtain ⟨s,hs,hm⟩ := exists_max_image Z card ⟨∅,hz⟩
  have he := (mem_filter.mp hs).2
  refine ⟨s,he,fun j => ?_⟩
  by_contra! hc
  obtain ⟨hj,hd⟩ := hc
  have hb : insert j s ∈ Z := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
    intro i hi k hk h
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hk with rfl|hk'
    · contradiction
    · exact (hd _ hk').symm
    · exact hd _ hi'
    · exact he _ hi' _ hk' h
  have hr := hm _ hb
  rw [card_insert_of_notMem hj] at hr
  omega

end Probe

end Kondo
