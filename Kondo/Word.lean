module

public import Kondo.RPart
public import Kondo.BaseVac

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

def stepUp (a : Orb) : Atom := if a = 0 then 1 else unit a 0

theorem stepUp_graded (a : Orb) : Graded (bit a) (stepUp a) := by
  by_cases ha : a = 0
  · subst a; simp [stepUp, Graded, bit]
  · simpa [stepUp, ha, show bit 0 = false by rfl] using unit_grade a 0

@[simp] theorem stepUp_zero : stepUp 0 = 1 := by simp [stepUp]
@[simp] theorem bit_zero : bit 0 = false := rfl

theorem stepUp_norm (a : Orb) :
    (stepUp a)ᵀ * stepUp a = if a = 0 then 1 else singlet := by
  by_cases h : a = 0 <;> simp [stepUp, h, unit_mul]

theorem stepUp_pair (a b : Orb) (ha : a ≠ 0) (hb : b ≠ 0) :
    stepUp a * stepUp b = 0 := by simp [stepUp, ha, hb, Ne.symm hb, unit_mul]

variable {V : Type} [Fintype V] (o : V → ℕ)

def maker (i : V) (a : Orb) : Op V := place o i (bit a) (stepUp a)

@[simp] theorem maker_zero (i : V) : maker o i 0 = 1 := by simp [maker]

theorem maker_norm (i : V) (a : Orb) :
    (maker o i a)ᵀ * maker o i a = if a = 0 then 1 else P i := by
  rw [maker, place_trans, place_mul, Bool.xor_self, place_false, stepUp_norm]
  split <;> simp [P]

theorem maker_pair (i : V) (a b : Orb) (ha : a ≠ 0) (hb : b ≠ 0) :
    maker o i a * maker o i b = 0 := by
  rw [maker, maker, place_mul, stepUp_pair _ _ ha hb, place_zero]

theorem maker_braid (ho : Function.Injective o) (i j : V) (a b : Orb) :
    maker o i a * maker o j b =
    signBit (bit a && bit b) • (maker o j b * maker o i a) := by
  by_cases h : i = j
  · subst j
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [maker_pair _ _ _ _ ha hb, maker_pair _ _ _ _ hb ha, smul_zero]
  exact place_swap o ho h (stepUp_graded a) (stepUp_graded b)

def wordList (x : Config V) (l : List V) : Op V :=
  (l.map fun i => maker o i (x i)).prod
def word (x : Config V) : Op V := wordList o x univ.toList

@[simp] theorem word_nil (x : Config V) : wordList o x [] = 1 := rfl
@[simp] theorem word_cons (x : Config V) (l : List V) (i : V) :
    wordList o x (i :: l) = maker o i (x i) * wordList o x l := rfl

theorem braid_list (x : Config V) (l : List V) (B : Op V) (v : V → ℝ)
    (h : ∀ i ∈ l, maker o i (x i) * B = v i • (B * maker o i (x i))) :
    wordList o x l * B = (l.map v).prod • (B * wordList o x l) := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons, mul_assoc, ih (fun j hj => h j (by simp [hj])), mul_smul_comm,
      ← mul_assoc, h i (by simp), smul_mul_assoc, mul_assoc, smul_smul, List.map_cons,
      List.prod_cons, mul_comm (v i)]

theorem braid_total (x : Config V) (B : Op V) (v : V → ℝ)
    (h : ∀ i, maker o i (x i) * B = v i • (B * maker o i (x i))) :
    word o x * B = (∏ i, v i) • (B * word o x) := by
  simpa [word] using braid_list o x univ.toList B v (fun i _ => h i)

def signPat (I : Pattern V) : ℝ := ∏ i, if I i = 2 then (-1:ℝ) else 1

theorem braid_word (x : Config V) (B : Op V) (p : Bool)
    (h : ∀ i, maker o i (x i) * B =
      signBit (bit (x i) && p) • (B * maker o i (x i))) :
    word o x * B = (if p then signPat (tags x) else 1) • (B * word o x) := by
  rw [braid_total o x B _ h]
  cases p <;> simp [tags, signPat, signBit, label_q]

theorem word_maker (ho : Function.Injective o) (x : Config V) (i : V) (a : Orb) :
    word o x * maker o i a =
    (if bit a then signPat (tags x) else 1) • (maker o i a * word o x) :=
  braid_word o x _ _ fun j => maker_braid o ho j i (x j) a

theorem word_local (ho : Function.Injective o) (x : Config V) {i : V} (h : x i = 0)
    {p : Bool} {A : Atom} (ha : Graded p A) :
    word o x * place o i p A =
    (if p then signPat (tags x) else 1) • (place o i p A * word o x) := by
  apply braid_word
  intro j
  by_cases hj : j = i
  · simp [hj, h]
  exact place_swap o ho hj (stepUp_graded _) ha

theorem wordList_comm (x : Config V) (l : List V) (B : Op V)
    (h : ∀ i ∈ l, maker o i (x i) * B = B * maker o i (x i)) :
    wordList o x l * B = B * wordList o x l := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [word_cons, mul_assoc, ih (fun j hj => h j (by simp [hj])), ← mul_assoc,
      h i (by simp), mul_assoc]

theorem word_even (ho : Function.Injective o) (x y : Config V) (h : signPat (tags x) = 1) :
    word o x * word o y = word o y * word o x := by
  symm
  apply wordList_comm
  intro i _
  rw [word_maker o ho, h]
  simp

end Kondo
