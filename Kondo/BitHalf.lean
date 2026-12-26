module

public import Kondo.BitLadder
public import Kondo.HalfOrder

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

def sideOrder : T → ℕ := Clifford.priority h

omit [Fintype T] in
theorem sideOrder_inj : Function.Injective (sideOrder h) := Clifford.priority_inj _

theorem before_right (x : Bits T) (i : U) (hi : x (l i) = false) :
    before (sideOrder h) (l i) x =
    before (ordering U) i (x ∘ l) * sProd (x ∘ l) := by
  have he : before (sideOrder h) (l i) x = after (ordering U) i (x ∘ l) := by
    rw [before,← Equiv.prod_comp (Equiv.ofBijective _ h),Fintype.prod_sum_type]
    simp only [Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr,sideOrder,Clifford.desc,
      not_lt.mpr (Clifford.before h i _).le,↓reduceIte,prod_const_one,mul_one]
    rfl
  rw [he,split_sign (ordering_injective U) i,Function.comp_apply,hi,show sig false = 1 from rfl,
    mul_one,← mul_assoc,before_sq,one_mul]

theorem before_left (x : Bits T) (i : U) :
    before (sideOrder h) (r i) x =
    before (ordering U) i (x ∘ r) * sProd (x ∘ l) := by
  rw [before,← Equiv.prod_comp (Equiv.ofBijective _ h),Fintype.prod_sum_type,mul_comm]
  simp only [Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr,sideOrder,Clifford.asc,
    Clifford.before,↓reduceIte]
  rfl

include h in
theorem both_parities (x : Bits T) : sProd x = sProd (x ∘ l) * sProd (x ∘ r) := by
  rw [sProd,← Equiv.prod_comp (Equiv.ofBijective _ h),Fintype.prod_sum_type]
  rfl

include h in
omit [Fintype T] [Fintype U] in
theorem flip_first (x : Bits T) (i : U) :
    flip (l i) x ∘ l = flip i (x ∘ l) ∧ flip (l i) x ∘ r = x ∘ r := by
  have hl : Function.Injective l := fun _ _ he => Sum.inl.inj (h.1 (a₁ := .inl _) (a₂ := .inl _) he)
  have hn (j : U) : r j ≠ l i := fun he => by
    have : Sum.inr j = (Sum.inl i : U ⊕ U) := h.1 he
    contradiction
  constructor
  · funext j
    by_cases he : j=i
    · simp [he]
    simp [flip_there he,flip_there (hl.ne he)]
  funext j
  simp [hn]

include h in
omit [Fintype T] [Fintype U] in
theorem swap_sides : Function.Bijective (Sum.elim r l) := by
  have he : Sum.elim r l = Sum.elim l r ∘ (Equiv.sumComm U U) := by
    funext x
    cases x <;> rfl
  rw [he]
  exact h.comp (Equiv.sumComm U U).bijective

end Pulse

end Kondo
