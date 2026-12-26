module

public import Kondo.ProbeDensity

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

variable [Fintype I]

omit [Fintype V] in
theorem packing (π : I → V → V) (back : V → V → I) (hb : ∀ i x, back x (π i x) = i)
    (W : Finset V) :
    ∃ s : Finset I, spaced (fun i => W.image (π i)) s ∧
      Fintype.card I ≤ s.card * (1+W.card^2) := by
  obtain ⟨s,hs,hm⟩ := spread (fun i => W.image (π i))
  let p := fun ij : I × V × V => back ij.2.1 (π ij.1 ij.2.2)
  let D := s ×ˢ W ×ˢ W
  have he : (univ : Finset I) ⊆ s ∪ D.image p := by
    intro j _
    rcases hm j with hj|⟨i,hi,h⟩
    · exact mem_union_left _ hj
    obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
    obtain ⟨y,hy',ey⟩ := mem_image.mp hx
    obtain ⟨z,hz,ez⟩ := mem_image.mp hy
    refine mem_union_right _ (mem_image.mpr ⟨(i,z,y),mem_product.mpr
      ⟨hi,mem_product.mpr ⟨hz,hy'⟩⟩,?_⟩)
    change back z (π i y) = j
    rw [ey,← ez,hb]
  refine ⟨s,hs,?_⟩
  have hc := (card_le_card he).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  simpa only [D,card_univ,card_product,pow_two,mul_add,mul_one] using hc

end Probe

end Kondo
