module

public import Kondo.Empty

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] (o : V → ℕ)

theorem jw_tensor (i : V) :
    jw o i = tensorOp (fun j => if o j < o i then diagonal parity else 1) := by
  ext x y
  have he (j : V) : (if o j < o i then diagonal parity else (1:Atom)) (x j) (y j) =
      if x j = y j then (if o j < o i then parity (x j) else 1) else 0 := by
    split <;> simp [Matrix.diagonal_apply, Matrix.one_apply]
  simp only [tensorOp_apply, he, Finset.prod_ite_zero, mem_univ, forall_true_left,
    jw, Matrix.diagonal_apply, funext_iff]

theorem jw_tensor_even (i : V) (A : V → Atom) (h : ∀ j, EvenLocal (A j)) :
    jw o i * tensorOp A = tensorOp A * jw o i := by
  rw [jw_tensor, tensorOp_mul, tensorOp_mul]
  apply congrArg tensorOp
  funext j
  split
  · exact h j
  · rw [one_mul,mul_one]

theorem unit_even (a : Orb) : EvenLocal (unit a a) := by
  simpa [EvenLocal, Graded] using unit_grade a a

theorem jw_cell (i : V) (x : Config V) : jw o i * cell x = cell x * jw o i :=
  jw_tensor_even o i _ fun _ => unit_even _

theorem jw_block (i : V) (I : Pattern V) : jw o i * block I = block I * jw o i :=
  jw_tensor_even o i _ fun _ => part_even _

theorem maker_change (i : V) (a : Orb) (x : Config V) (h : x i = 0) :
    maker o i a * cell x * (maker o i a)ᵀ = cell (Function.update x i a) := by
  have he : atSite i (stepUp a) * cell x * atSite i (stepUp a)ᵀ =
      cell (Function.update x i a) := by
    rw [cell, local_tensor, tensor_local, cell]
    apply congrArg tensorOp
    funext j
    by_cases hh : j = i
    · subst j
      by_cases ha : a = 0
      · simp [ha,h]
      · simp only [Function.update_self, h, stepUp, ha, ↓reduceIte, unit_trans, unit_mul]
    · simp [hh]
  rw [maker, place_trans]
  cases bit a
  · exact he
  · rw [place_true, place_true, jw_here, mul_assoc (atSite i (stepUp a)), jw_cell,
      ← mul_assoc (atSite i (stepUp a)), mul_assoc, ← mul_assoc (jw o i), jw_twice, one_mul]
    exact he

def partialX (x : Config V) (l : List V) : Config V := fun i => if i ∈ l then x i else 0

theorem wordList_excites (x : Config V) (l : List V) (hl : l.Nodup) :
    wordList o x l * block 0 * (wordList o x l)ᵀ = cell (partialX x l) := by
  induction l with
  | nil =>
    have hz : partialX x [] = 0 := by ext; simp [partialX]
    simp [hz]
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have he : partialX x (i :: l) = Function.update (partialX x l) i (x i) := by
      funext j
      by_cases hh : j = i <;> simp [hh,partialX]
    rw [word_cons, transpose_mul, ← mul_assoc, mul_assoc (maker o i (x i)),
      mul_assoc (maker o i (x i)), ih hn, he, maker_change o i _ _ (by simp [partialX,hi])]

theorem word_excites (x : Config V) :
    word o x * block 0 * (word o x)ᵀ = cell x := by
  have he : partialX x univ.toList = x := by funext i; simp [partialX]
  exact (wordList_excites o x univ.toList (nodup_toList _)).trans (congrArg cell he)

end Kondo
