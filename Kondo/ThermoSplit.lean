module

public import Kondo.ThermoDrift
public import Kondo.ThermoIso
public import Kondo.ThermoField

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Thermo

open Choi Mirror

variable {V W D I : Type} [Fintype V] [Fintype W] [Fintype D] [Fintype I] [DecidableEq I]
  {l r : W → V} (h : Function.Bijective (Sum.elim l r))
  {J K : V → V → ℝ} {η f a b : V → ℝ} {σ : W → ℝ} {Z : Atom}
  {A B X Y : Op V} {c d t T : ℝ}

omit [Fintype D] in
theorem split_score (hk : RefKernel l r K)
    {F : D → D → V → Op V} {A : D → W → Op W}
    (hf : ∀ x y, Mapped h (F x y) (A x) (A y))
    (ht : ∀ x y, Mapped h (fun i => (F x y i)ᵀ) (fun i => (A x i)ᵀ) (fun i => (A y i)ᵀ))
    (ha : ∀ x, Mirror.usual (A x)) :
    Split (fun x y => iso (base h) (score K (F x y))) := by
  refine ⟨_,fun x => score (fun i j => K (l i) (l j)) (A x),
    (paired hk.pos (fun x i => (A x i)ᵀ)).add (paired hk.pos A),fun x y => ?_⟩
  exact score_iso h hk (hf x y) (ht x y) (ha y)

theorem split_field (hk : RefKernel l r K)
    (he : ∀ i, η (r i) = -η (l i)) (hz : skew Z) (ht : Zᵀ = Z ∨ Zᵀ = -Z ∧ f = 0) :
    Split (fun x y => iso (base h) (score K (component η (joined h f x y) Z))) := by
  apply split_score h hk (A := fun x => component (η ∘ l) (halves (l := l) (r := r) f x) Z)
  · intro x y
    simpa only [joined,show ∀ u v : W → ℝ, glue h u v ∘ l = u by
        intro u v; funext i; simp,show ∀ u v : W → ℝ, glue h u v ∘ r = v by
        intro u v; funext i; simp] using! fields h he hz (joined h f x y)
  · intro x y
    simpa only [joined,show ∀ u v : W → ℝ, glue h u v ∘ l = u by
        intro u v; funext i; simp,show ∀ u v : W → ℝ, glue h u v ∘ r = v by
        intro u v; funext i; simp] using! fields_t h he hz (joined h f x y) (ht.imp_right And.left)
  intro x
  exact good_component _ _ (ht.imp_right fun hs => ⟨hs.1,by rw [hs.2]; cases x <;> rfl⟩)

end Thermo

end Kondo
