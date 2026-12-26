module

public import Kondo.ReflectAtom
public import Kondo.Excite

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def priority : V → ℕ :=
  Sum.elim (fun i => Fintype.card W - ordering W i)
    (fun i => Fintype.card W + 1 + ordering W i) ∘ (Equiv.ofBijective _ h).symm

omit [Fintype V] in
theorem first (i : W) : priority h (l i) = Fintype.card W - ordering W i := by
  unfold priority
  change Sum.elim _ _ ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] in
theorem last (i : W) : priority h (r i) = Fintype.card W + 1 + ordering W i := by
  unfold priority
  change Sum.elim _ _ ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem in_range (i : W) : ordering W i < Fintype.card W := (Fintype.equivFin W i).isLt

omit [Fintype V] in
theorem before (i j : W) : priority h (l i) < priority h (r j) := by
  rw [first,last]
  omega

omit [Fintype V] in
theorem desc (i j : W) : priority h (l j) < priority h (l i) ↔ ordering W i < ordering W j := by
  rw [first,first]
  have := in_range i
  omega

omit [Fintype V] in
theorem asc (i j : W) : priority h (r j) < priority h (r i) ↔ ordering W j < ordering W i := by
  rw [last,last]
  omega

omit [Fintype V] in
theorem priority_inj : Function.Injective (priority h) := by
  intro a b
  obtain ⟨i,rfl⟩ := h.2 a
  obtain ⟨j,rfl⟩ := h.2 b
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,first]
      intro hh
      have h1 := in_range i
      have h2 := in_range j
      exact congrArg l (ordering_injective W (by omega))
    | inr j => exact fun e => False.elim ((before h i j).ne e)
  | inr i =>
    cases j with
    | inl j => exact fun e => False.elim ((before h j i).ne e.symm)
    | inr j =>
      simp only [Sum.elim_inr,last]
      exact fun e => congrArg r (ordering_injective W (by omega))

theorem raw_tensor (A : V → Atom) (v : Config V → ℝ) :
    raw h (tensorOp A *ᵥ v) =
      tensorOp (A ∘ l) * raw h v * (tensorOp (A ∘ r))ᵀ := by
  ext x y
  rw [raw_apply,mulVec,dotProduct,← Equiv.sum_comp (join h),Fintype.sum_prod_type,
    Matrix.mul_apply,sum_comm]
  have hh (a b : Config W) : tensorOp A (sew h x y) (sew h a b) =
      tensorOp (A ∘ l) x a * tensorOp (A ∘ r) y b := by
    rw [tensorOp_apply,← Equiv.prod_comp (Equiv.ofBijective _ h),Fintype.prod_sum_type]
    simp only [Equiv.ofBijective_apply,Sum.elim_inl,Sum.elim_inr,sew_l,sew_r]
    rfl
  simp only [Matrix.mul_apply,Finset.sum_mul,transpose_apply,raw_apply]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by
    change tensorOp A (sew h x y) (sew h a b) * _ = _
    rw [hh]
    change _ * v (sew h a b) = _
    ring

end Clifford

end Kondo
