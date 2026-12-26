module

public import Kondo.Word

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

def active (I : Pattern V) : Finset V := univ.filter fun i => I i ≠ 0
def emptyAt (S : Finset V) : Op V := tensorOp fun i => if i ∈ S then singlet else 1

@[simp] theorem active_mem (i : V) (I : Pattern V) : i ∈ active I ↔ I i ≠ 0 := by
  simp [active]

@[simp] theorem active_tags (x : Config V) (i : V) : i ∈ active (tags x) ↔ x i ≠ 0 := by
  simp [tags,label_z]

@[simp] theorem emptyAt_nil : emptyAt (∅ : Finset V) = 1 := by simp [emptyAt]

@[simp] theorem emptyAt_all : emptyAt (univ : Finset V) = block 0 := by
  simp [emptyAt,block]; rfl

@[simp] theorem emptyAt_trans (S : Finset V) : (emptyAt S)ᵀ = emptyAt S := by
  simp [emptyAt, apply_ite Matrix.transpose]

theorem emptyAt_insert (S : Finset V) (i : V) :
    emptyAt (insert i S) = P i * emptyAt S := by
  simp only [emptyAt, P, local_tensor]
  apply congrArg tensorOp
  funext j
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [hi, singlet_square]
  · simp [h]

theorem emptyAt_union (S R : Finset V) :
    emptyAt S * emptyAt R = emptyAt (S ∪ R) := by
  rw [emptyAt, emptyAt, tensorOp_mul, emptyAt]
  apply congrArg tensorOp
  funext j
  by_cases h : j ∈ S <;> by_cases k : j ∈ R <;> simp [h,k,singlet_square]

@[simp] theorem emptyAt_sq (S : Finset V) : emptyAt S * emptyAt S = emptyAt S := by
  rw [emptyAt_union, union_idempotent]

@[simp] theorem emptyAt_vac (S : Finset V) : emptyAt S * block 0 = block 0 := by
  rw [← emptyAt_all, emptyAt_union, Finset.union_eq_right.mpr (subset_univ _)]

theorem emptyAt_push (S : Finset V) (I : Pattern V) (h : ∀ i ∈ S, I i = 0) :
    emptyAt S * block I = block I := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [emptyAt_insert, mul_assoc, ih (fun j hj => h j (by simp [hj])), P_block]
    simp [h i (by simp)]

variable (o : V → ℕ)

theorem maker_P (ho : Function.Injective o) {i j : V} (h : j ≠ i) (a : Orb) :
    maker o j a * P i = P i * maker o j a := by
  simpa only [maker, P, Bool.and_false, sign_false, one_smul, place_false] using
    place_swap o ho h (stepUp_graded a) (even_graded evenP)

theorem wordList_norm (ho : Function.Injective o) (x : Config V) (l : List V) (hl : l.Nodup) :
    (wordList o x l)ᵀ * wordList o x l = emptyAt (l.toFinset ∩ active (tags x)) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hn := List.nodup_cons.mp hl
    have hc := wordList_comm o x l (P i) fun j hj =>
      maker_P o ho (show j ≠ i from fun he => hn.1 (he ▸ hj)) _
    rw [word_cons, transpose_mul, mul_assoc, ← mul_assoc (maker o i _)ᵀ,
      maker_norm, List.toFinset_cons]
    by_cases hh : x i = 0
    · have he : insert i l.toFinset ∩ active (tags x) = l.toFinset ∩ active (tags x) := by
        ext j
        by_cases h : j = i <;> simp [tags,label_z,h,hh]
      simp only [hh, ↓reduceIte, one_mul, ih hn.2, he]
    · have he : insert i l.toFinset ∩ active (tags x) =
          insert i (l.toFinset ∩ active (tags x)) := by
        ext j
        by_cases h : j = i <;> simp [tags,label_z,h,hh]
      simp only [hh, ↓reduceIte, ← hc, ← mul_assoc, ih hn.2, he]
      rw [← show emptyAt {i} = P i by simpa using emptyAt_insert (∅ : Finset V) i,
        emptyAt_union]
      simp

theorem word_norm (ho : Function.Injective o) (x : Config V) :
    (word o x)ᵀ * word o x = emptyAt (active (tags x)) := by
  simpa [word] using wordList_norm o ho x univ.toList (Finset.nodup_toList _)

end Kondo
