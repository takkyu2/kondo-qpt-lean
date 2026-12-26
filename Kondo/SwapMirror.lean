module

public import Kondo.SignedCov
public import Kondo.MirrorClaim

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

variable {J : V → V → ℝ} {η : V → ℝ} {σ : W → ℝ} {d : ℝ}

def glue {D : Type} (a b : W → D) : V → D :=
  Sum.elim a b ∘ (Equiv.ofBijective _ h).symm

omit [Fintype V] [Fintype W] in
@[simp] theorem glue_left {D : Type} (a b : W → D) (i : W) :
    glue h a b (l i) = a i := by
  change Sum.elim a b ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [Fintype W] in
@[simp] theorem glue_right {D : Type} (a b : W → D) (i : W) :
    glue h a b (r i) = b i := by
  change Sum.elim a b ((Equiv.ofBijective _ h).symm ((Equiv.ofBijective _ h) (.inr i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

omit [Fintype V] [Fintype W] in
theorem glue_inv : Function.Involutive (glue h r l) := by
  intro i
  obtain ⟨i,rfl⟩ := h.2 i
  cases i <;> simp

def swapSides : Equiv.Perm V := (glue_inv h).toPerm

omit [Fintype V] [Fintype W] in
theorem swap_sign (hs : ∀ i, σ i * σ i = 1) (i : V) :
    glue h σ σ i * glue h σ σ i = 1 := by
  obtain ⟨i,rfl⟩ := h.2 i
  cases i <;> simp [hs]

omit [Fintype V] [Fintype W] in
theorem swap_entry (hj : ∀ i j, J i j = J j i)
    (hs : ∀ i, σ i * σ i = 1)
    (hi : ∀ i j, J (r i) (r j) = J (l i) (l j) * (σ i * σ j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0) (i j : V) :
    J (swapSides h i) (swapSides h j) = J i j * (glue h σ σ i * glue h σ σ j) := by
  change J (glue h r l i) (glue h r l j) = _
  obtain ⟨i,rfl⟩ := h.2 i
  obtain ⟨j,rfl⟩ := h.2 j
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [hi]
    | inr j =>
      by_cases he : i = j
      · simp [he,hj (r j),hs]
      simp [hj (r i),hm i j he,hm j i (Ne.symm he)]
  | inr i =>
    cases j with
    | inl j =>
      by_cases he : i = j
      · simp [he,hj (r j),hs]
      simp [hj (r i),hm i j he,hm j i (Ne.symm he)]
    | inr j =>
      simp only [Sum.elim_inr,glue_right,hi]
      rw [mul_assoc,mul_mul_mul_comm (σ i),hs,hs,one_mul,mul_one]

end Mirror

end Kondo
