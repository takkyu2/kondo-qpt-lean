module

public import Kondo.TimeCloud

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T D V : Type} [DecidableEq T] [DecidableEq D] [Fintype D] [Fintype V]
  {o : T → ℕ} {C : T → D → ℝ → Op V} {w : T → ℝ}
  {A : Finset T} {i : T} {S R : Finset (T × D × D)}

namespace Cloud

variable (F : Cloud T D V)

omit [Fintype D] [DecidableEq D] in
theorem far_roots (hf : F.far S R) : Disjoint (roots S) (roots R) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,he⟩ := mem_image.mp hj
  exact disjoint_left.mp (hf x hx y hy) (F.root x) (he ▸ F.root y)

omit [Fintype D] [DecidableEq D] [DecidableEq T] in
theorem far_sets (hf : F.far S R) : Disjoint S R := by
  exact disjoint_left.mpr fun x hx hy =>
    disjoint_left.mp (hf x hx x hy) (F.root x) (F.root x)

omit [Fintype D] in
theorem far_distinct (hf : F.far S R) :
    distinct (S ∪ R) ↔ distinct S ∧ distinct R := by
  have h : Disjoint (S : Set (Branch T D)) (R : Set (Branch T D)) :=
    disjoint_coe.mpr (F.far_sets hf)
  rw [distinct,coe_union,Set.injOn_union h]
  refine ⟨fun hx => ⟨hx.1,hx.2.1⟩,fun hx => ⟨hx.1,hx.2,?_⟩⟩
  intro x hx y hy he
  exact disjoint_left.mp (F.far_roots hf) (root_mem hx) (he.symm ▸ root_mem hy)

omit [Fintype D] [DecidableEq D] in
theorem restrict (h : distinct R) (hs : S ⊆ R) (p : D × D → D) :
    ordered o (chosen F.path p R) (roots S) = ordered o (chosen F.path p S) (roots S) := by
  apply ordered_congr
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  have d : distinct S := Set.InjOn.mono (coe_subset.mpr hs) h
  rw [chosen_eq h (hs hx),chosen_eq d hx]

omit [Fintype D] in
theorem split_paths (hf : F.far S R) (h : distinct (S ∪ R))
    (p q : D × D → D) (hp : ∀ d, p d = d.1 ∨ p d = d.2) (hq : ∀ d, q d = d.1 ∨ q d = d.2) :
    let L := chosen F.path p (S ∪ R)
    let M := chosen F.path q (S ∪ R)
    ∀ i ∈ roots S, ∀ j ∈ roots R, ∀ x y,
      L i x * M j y = -(M j y * L i x) ∧ L i x * (M j y)ᵀ = -((M j y)ᵀ * L i x) := by
  dsimp only
  intro i hi j hj x y
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
  rw [chosen_eq h (mem_union_left _ ha),chosen_eq h (mem_union_right _ hb)]
  refine F.apart _ _ _ _ (Disjoint.mono ?_ ?_ (hf a ha b hb)) x y
  · rcases hp a.2 with he|he <;> rw [he] <;> first | exact subset_union_left | exact subset_union_right
  · rcases hq b.2 with he|he <;> rw [he] <;> first | exact subset_union_left | exact subset_union_right

end Cloud

end Polymer

end Kondo
