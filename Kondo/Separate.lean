module

public import Kondo.Excite

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

theorem empty_cell (S : Finset V) (x : Config V) :
    emptyAt S * cell x = if ∀ i ∈ S, x i = 0 then cell x else 0 := by
  rw [emptyAt, cell, tensorOp_mul]
  split
  next h =>
    apply congrArg tensorOp
    funext i
    by_cases hi : i ∈ S
    · simp [hi, h i hi, singlet_square]
    · simp [hi]
  next h =>
    push Not at h
    obtain ⟨i,hi,hne⟩ := h
    exact tensorOp_zero (i := i) (by simp [hi, singlet_unit, hne])

theorem empty_orth {S : Finset V} {I : Pattern V} {i : V} (h : i ∈ S) (hi : I i ≠ 0) :
    emptyAt S * block I = 0 := by
  rw [emptyAt, block, tensorOp_mul]
  apply tensorOp_zero (i := i)
  simp only [h, ↓reduceIte]
  change part 0 * part (I i) = 0
  simp [part_mul, Ne.symm hi]

theorem mat_vanish {A : Op V} (h : Aᵀ * A = 0) : A = 0 := by
  rw [← Matrix.conjTranspose_mul_self_eq_zero, conjTranspose_eq_transpose_of_trivial]
  exact h

theorem mat_source {A B : Op V} (hb : Bᵀ = B) (he : B * B = B) (h : Aᵀ * A = B) :
    A * B = A := by
  apply sub_eq_zero.mp
  apply mat_vanish
  have hf : Aᵀ * (A * B - A) = 0 := by rw [mul_sub, ← mul_assoc, h, he, sub_self]
  rw [transpose_sub, transpose_mul, hb, sub_mul, mul_assoc, hf, mul_zero, sub_self]

variable (o : V → ℕ)
def Exterior (S : Finset V) (B : Op V) : Prop :=
  ∀ i ∉ S, ∀ a, maker o i a * B = B * maker o i a

theorem separates {S : Finset V} {A : Op V} (hc : Exterior o S A) (h : A * block 0 = 0) :
    A * emptyAt S = 0 := by
  have he (x : Config V) : A * (emptyAt S * cell x) = 0 := by
    rw [empty_cell]
    split
    next hs =>
      have hm : word o x * A = A * word o x := by
        apply wordList_comm
        intro i _
        by_cases hi : i ∈ S
        · simp [hs i hi]
        exact hc i hi _
      rw [← word_excites o, ← mul_assoc, ← mul_assoc, ← hm, mul_assoc _ A,
        h, mul_zero, zero_mul]
    next => rw [mul_zero]
  have hh := sum_eq_zero (s := univ) (fun x _ => he x)
  rwa [← Finset.mul_sum, ← Finset.mul_sum, cell_sum, mul_one] at hh

theorem determined {A B : Op V} (ha : Exterior o ∅ A) (hb : Exterior o ∅ B)
    (h : A * block 0 = B * block 0) : A = B := by
  have hc : Exterior o ∅ (A-B) := by
    intro i hi a
    rw [mul_sub, sub_mul, ha i hi a, hb i hi a]
  have hh := separates o hc (by rw [sub_mul,h,sub_self])
  rwa [emptyAt_nil, mul_one, sub_eq_zero] at hh

theorem word_source (ho : Function.Injective o) (x : Config V) :
    word o x * emptyAt (active (tags x)) = word o x :=
  mat_source (emptyAt_trans _) (emptyAt_sq _) (word_norm o ho x)

theorem word_hit (ho : Function.Injective o) (x : Config V) :
    cell x * word o x * block 0 = word o x * block 0 := by
  rw [← word_excites o, mul_assoc _ (word o x)ᵀ, word_norm o ho, mul_assoc _ (emptyAt _),
    emptyAt_vac, mul_assoc, block_sq]

theorem tagged_hit (ho : Function.Injective o) (I : Pattern V) (x : Config V) :
    block I * (word o x * block 0) =
    if tags x = I then word o x * block 0 else 0 := by
  conv_lhs => rw [← word_hit o ho x]
  rw [← mul_assoc, ← mul_assoc, block_cell]
  split
  · exact word_hit o ho x
  · simp

end Kondo
