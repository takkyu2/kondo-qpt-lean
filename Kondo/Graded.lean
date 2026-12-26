module

public import Kondo.Block

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- A parity bit is true on odd operators; the occupation parity of the vacuum
is negative, so the charged *excitations* have true bit. -/
def signBit (p : Bool) : ℝ := if p then -1 else 1

@[simp] theorem sign_false : signBit false = 1 := rfl
@[simp] theorem sign_true : signBit true = -1 := rfl

theorem sign_square (p : Bool) : signBit p * signBit p = 1 := by
  cases p <;> simp

theorem sign_xor (p q : Bool) : signBit (p ^^ q) = signBit p * signBit q := by
  cases p <;> cases q <;> simp

def Graded (p : Bool) (A : Atom) : Prop :=
  diagonal parity * A = signBit p • (A * diagonal parity)

theorem even_graded {A : Atom} (h : EvenLocal A) : Graded false A := by
  simpa [Graded, EvenLocal] using h

theorem Graded.transpose {p : Bool} {A : Atom} (h : Graded p A) : Graded p Aᵀ := by
  have he := congrArg Matrix.transpose h
  simp only [transpose_mul, transpose_smul, diagonal_transpose] at he
  rw [Graded, he, smul_smul, sign_square, one_smul]

theorem Graded.mul {p q : Bool} {A B : Atom} (ha : Graded p A) (hb : Graded q B) :
    Graded (p ^^ q) (A * B) := by
  rw [Graded, ← mul_assoc, ha, smul_mul_assoc, mul_assoc, hb, mul_smul_comm,
    smul_smul, ← sign_xor, mul_assoc]

theorem lower_odd (s : Bool) : Graded true (lower s) := by
  rw [Graded, sign_true, neg_one_smul, local_parity]

variable {V : Type} [Fintype V] (o : V → ℕ)

def place (i : V) (p : Bool) (A : Atom) : Op V :=
  if p then jw o i * atSite i A else atSite i A

@[simp] theorem place_false (i : V) (A : Atom) : place o i false A = atSite i A := rfl
@[simp] theorem place_true (i : V) (A : Atom) :
    place o i true A = jw o i * atSite i A := rfl

@[simp] theorem place_zero (i : V) (p : Bool) : place o i p 0 = 0 := by
  cases p <;> simp

@[simp] theorem place_trans (i : V) (p : Bool) (A : Atom) :
    (place o i p A)ᵀ = place o i p Aᵀ := by
  cases p <;> simp [jw_here]

theorem place_smul (i : V) (p : Bool) (t : ℝ) (A : Atom) :
    place o i p (t • A) = t • place o i p A := by
  cases p <;> simp [lift_smul]

theorem place_add (i : V) (p : Bool) (A B : Atom) :
    place o i p (A+B) = place o i p A + place o i p B := by
  cases p <;> simp [lift_add, mul_add]

theorem place_mul (i : V) (p q : Bool) (A B : Atom) :
    place o i p A * place o i q B = place o i (p ^^ q) (A * B) := by
  cases p <;> cases q
  · simp [lift_mul]
  · simp only [place_true, place_false, Bool.false_xor, lift_mul]
    rw [← mul_assoc, ← jw_here, mul_assoc]
  · simp [lift_mul, mul_assoc]
  · simp only [place_true, Bool.xor_self, place_false, lift_mul]
    rw [mul_assoc, ← mul_assoc (atSite i A), ← jw_here, ← mul_assoc,
      ← mul_assoc, jw_twice, one_mul]

theorem place_swap (ho : Function.Injective o) {i j : V} (hij : i ≠ j)
    {p q : Bool} {A B : Atom} (ha : Graded p A) (hb : Graded q B) :
    place o i p A * place o j q B =
      signBit (p && q) • (place o j q B * place o i p A) := by
  cases p <;> cases q
  · simpa using disjoint_sites hij A B
  · have h : EvenLocal A := by simpa [EvenLocal, Graded] using ha
    simp only [place_false, place_true, Bool.false_and, sign_false, one_smul]
    rw [← mul_assoc, ← jw_even o j i h, mul_assoc, disjoint_sites hij, mul_assoc]
  · have h : EvenLocal B := by simpa [EvenLocal, Graded] using hb
    simp only [place_false, place_true, Bool.and_false, sign_false, one_smul]
    rw [← mul_assoc (atSite j B), ← jw_even o i j h, mul_assoc, mul_assoc, disjoint_sites hij]
  · simp only [Graded, sign_true, neg_one_smul] at ha hb
    simpa using odd_different o ho hij A B ha hb

end Kondo
