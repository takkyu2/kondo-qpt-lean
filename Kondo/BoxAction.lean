module

public import Kondo.PairMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

theorem raw_left (i : W) (A : Atom) (v : Config V → ℝ) :
    raw h (atSite (l i) A *ᵥ v) = atSite i A * raw h v := by
  have hh (x y : Config W) (b : Orb) :
      Function.update (sew h x y) (l i) b = sew h (Function.update x i b) y := by
    have hu (j : W) : r j ≠ l i := fun h' => by
      have := @h.1 (.inr j) (.inl i) h'
      contradiction
    have hi (j : W) : l j = l i ↔ j = i := by
      simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inl j) (.inl i))
    funext z
    obtain ⟨j,rfl⟩ := h.2 z
    cases j <;> simp [Function.update_apply,hi,hu]
  ext x y
  change _ = (atSite i A *ᵥ (fun z => raw h v z y)) x
  simp only [raw_apply,act,sew_l,hh]

theorem raw_right (i : W) (A : Atom) (v : Config V → ℝ) :
    raw h (atSite (r i) A *ᵥ v) = raw h v * (atSite i A)ᵀ := by
  have hh (x y : Config W) (b : Orb) :
      Function.update (sew h x y) (r i) b = sew h x (Function.update y i b) := by
    have hu (j : W) : l j ≠ r i := fun h' => by
      have := @h.1 (.inl j) (.inr i) h'
      contradiction
    have hi (j : W) : r j = r i ↔ j = i := by
      simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inr j) (.inr i))
    funext z
    obtain ⟨j,rfl⟩ := h.2 z
    cases j <;> simp [Function.update_apply,hi,hu]
  ext x y
  have hr : (raw h v * (atSite i A)ᵀ) x y = (atSite i A *ᵥ raw h v x) y := by
    simp only [Matrix.mul_apply,transpose_apply,mulVec,dotProduct]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hr]
  simp only [raw_apply,act,sew_r,hh]

end Mirror

end Kondo
