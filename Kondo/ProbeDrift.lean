module

public import Kondo.ProbeMove
public import Kondo.ProbeQuote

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

variable (π : Motion J) {F : V × V → ℝ}

def pushed (π : Motion J) (F : V × V → ℝ) (x : V × V) :=
  F (π.site.symm x.1,π.site.symm x.2)

omit [Fintype V] in
theorem pushed_skew (h : Arrows.Skew F) : Arrows.Skew (pushed π F) := fun _ _ => h _ _

theorem pushed_cost (hπ : ∀ i, π.sign i = 1) (F : V × V → ℝ) :
    Arrows.cost J (pushed π F) = Arrows.cost J F := by
  rw [Arrows.cost,Arrows.cost,← Equiv.sum_comp π.site]
  refine sum_congr rfl fun i _ => ?_
  rw [Arrows.row,Arrows.row,← Equiv.sum_comp π.site]
  simp only [pushed,Equiv.symm_apply_apply,π.hop,hπ,mul_one]

theorem pushed_source (hπ : ∀ i, π.sign i = 1) (he : ∀ i, η (π.site i) = η i)
    (F : V × V → ℝ) :
    Arrows.source J η (pushed π F) = moved π (Arrows.source J η F) := by
  funext x
  obtain ⟨i,rfl⟩ := π.site.surjective x
  rw [at_move,Arrows.source,Arrows.source,← Equiv.sum_comp π.site]
  simp only [pushed,he,Equiv.symm_apply_apply,π.hop,hπ,mul_one]

theorem moved_size (v : V → ℝ) : ∑ i, |moved π v i| = ∑ i, |v i| :=
  Equiv.sum_comp π.site.symm (fun i => |v i|)

omit [Fintype V] in
theorem moved_on (h : supported U f) : supported (U.image π.site) (moved π f) := by
  intro x hx
  obtain ⟨i,rfl⟩ := π.site.surjective x
  rw [at_move]
  exact h i (fun hi => hx (mem_image_of_mem _ hi))

omit [Fintype V] in
theorem push_row (h : ∀ x, F x ≠ 0 → x.1 ∈ U) (x : V × V) (hx : pushed π F x ≠ 0) :
    x.1 ∈ U.image π.site := mem_image.mpr ⟨_,h _ hx,π.site.apply_symm_apply _⟩

end Probe

end Kondo
