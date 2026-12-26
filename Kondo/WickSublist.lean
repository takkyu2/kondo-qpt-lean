module

public import Kondo.WickMap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {I : Type} {C : I → I → ℝ} {x : I} {A : List I}

/-- The recursion invokes its argument only on one-letter deletions. -/
theorem cut_sublist {f g : List I → ℝ}
    (h : ∀ w, w.Sublist A → w.length+1 = A.length → f w = g w) :
    cut C x A f = cut C x A g := by
  induction A generalizing f g with
  | nil => rfl
  | cons y A ih =>
    rw [cut_cons,cut_cons,h A (List.Sublist.cons y (List.Sublist.refl A)) rfl]
    exact congrArg (_ - ·) (ih fun w hw ht =>
      h (y::w) (List.Sublist.cons_cons y hw) (by simp [ht]))

end Wick

end Kondo
