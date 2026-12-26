module

public import Kondo.BitHalf

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U : Type} [Fintype T] [Fintype U] {l r : U → T}
  (h : Function.Bijective (Sum.elim l r))

def mergeSide {Y : Type} (a b : U → Y) : T → Y :=
  Sum.elim a b ∘ (Equiv.ofBijective _ h).symm

omit [Fintype T] [Fintype U] in
@[simp] theorem merge_l {Y : Type} (a b : U → Y) (i : U) :
    mergeSide h a b (l i) = a i := by
  change Sum.elim _ _ ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inl i))) = _
  rw [Equiv.symm_apply_apply]; rfl

omit [Fintype T] [Fintype U] in
@[simp] theorem merge_r {Y : Type} (a b : U → Y) (i : U) :
    mergeSide h a b (r i) = b i := by
  change Sum.elim _ _ ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inr i))) = _
  rw [Equiv.symm_apply_apply]; rfl

theorem merge_sum {Y : Type} [AddCommMonoid Y] (a b : U → Y) :
    (∑ i, mergeSide h a b i) = ∑ j, a j + ∑ j, b j := by
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h),Fintype.sum_sum_type]
  simp only [Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr,merge_l,merge_r]

end Pulse

end Kondo
