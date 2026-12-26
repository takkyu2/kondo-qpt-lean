module

public import Kondo.Column

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V} {A B : Op V}

theorem recover_block (h : ∀ i, partAt i (I i) * A = A) : block I * A = A := by
  have he : (∑ J, block J * A) = A := by rw [← Finset.sum_mul, block_sum, one_mul]
  rw [sum_eq_single I] at he
  · exact he
  · intro J _ hj
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hj
    rw [← h i, ← mul_assoc, block_partAt]
    simp [hi]
  · simp

theorem empty_piece {S : Finset V} {i : V} (h : i ∈ S) : emptyAt S * P i = emptyAt S := by
  have he : P i * emptyAt S = emptyAt S := by rw [← emptyAt_insert, insert_eq_of_mem h]
  simpa using congrArg Matrix.transpose he

theorem empty_mul {S : Finset V} (h : ∀ i ∈ S, A * P i = A) : A * emptyAt S = A := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [emptyAt_insert, ← mul_assoc, h i (by simp), ih (fun j hj => h j (by simp [hj]))]

theorem maker_active (o : V → ℕ) (i : V) {a : Orb} (h : a ≠ 0) :
    partAt i (label a) * maker o i a = maker o i a := by
  change place o i false (part _) * place o i _ _ = _
  rw [place_mul, Bool.false_xor]
  simp [maker,stepUp,h,part_unit]

theorem wordList_active (ho : Function.Injective o) (x : Config V) (i : V)
    (hi : x i ≠ 0) (l : List V) (hl : i ∈ l) :
    partAt i (label (x i)) * wordList o x l = wordList o x l := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    rw [word_cons, ← mul_assoc]
    by_cases hij : i = j
    · subst j
      rw [maker_active _ _ hi]
    · have hc : partAt i (label (x i)) * maker o j (x j) =
          maker o j (x j) * partAt i (label (x i)) := by
        simpa only [partAt, maker, Bool.false_and, place_false, sign_false, one_smul] using
          place_swap o ho hij (even_graded (part_even (label (x i)))) (stepUp_graded (x j))
      rw [hc, mul_assoc, ih ((List.mem_cons.mp hl).resolve_left hij)]

/-- Creates precisely I on its support. Outside that support the only action
allowed is the Jordan-Wigner sign required by the charge parity. -/
structure Pure (o : V → ℕ) (I : Pattern V) (A : Op V) : Prop where
  src : A * emptyAt (active I) = A
  dst : ∀ i, I i ≠ 0 → partAt i (I i) * A = A
  away : ∀ i, I i = 0 → ∀ p B, Graded p B →
    A * place o i p B = (if p then signPat I else 1) • (place o i p B * A)

theorem word_pure (ho : Function.Injective o) (x : Config V) :
    Pure o (tags x) (word o x) := by
  refine ⟨word_source o ho x, ?_, ?_⟩
  · intro i hi
    exact wordList_active ho x i (mt (label_z _).mpr hi) _ (by simp)
  · intro i hi p B hb
    exact word_local o ho x ((label_z _).mp hi) hb

theorem Pure.zero (o : V → ℕ) (I : Pattern V) : Pure o I 0 := by
  constructor <;> intros <;> simp

theorem Pure.add (ha : Pure o I A) (hb : Pure o I B) : Pure o I (A+B) := by
  refine ⟨by rw [add_mul, ha.src, hb.src], ?_, ?_⟩
  · intro i hi
    rw [mul_add, ha.dst i hi, hb.dst i hi]
  · intro i hi p D hd
    rw [add_mul, ha.away i hi p D hd, hb.away i hi p D hd, mul_add, smul_add]

theorem Pure.smul (ha : Pure o I A) (a : ℝ) : Pure o I (a • A) := by
  refine ⟨by rw [smul_mul_assoc, ha.src], ?_, ?_⟩
  · intro i hi
    rw [mul_smul_comm, ha.dst i hi]
  · intro i hi p D hd
    rw [smul_mul_assoc, ha.away i hi p D hd, mul_smul_comm, smul_comm]

theorem Pure.sum {D : Type} (s : Finset D) (f : D → Op V) (h : ∀ i ∈ s, Pure o I (f i)) :
    Pure o I (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Pure.zero _ _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

end Kondo
