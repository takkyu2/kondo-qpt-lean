module

public import Kondo.Projectors

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-!
Four real Majorana matrices. The skew one has transpose equal to its negative.
The singlet compresses the four-by-four Gram matrix to the identity.
-/

abbrev Leg := Bool × Bool

def maj0 (m : Leg) : Atom :=
  if m.2 then (lower m.1)ᵀ - lower m.1 else (lower m.1)ᵀ + lower m.1

def opposite (m : Leg) : Leg := (m.1, !m.2)
def phase (m : Leg) : ℝ := if m.2 then 1 else -1

theorem maj0_odd (m : Leg) :
    diagonal parity * maj0 m = -(maj0 m * diagonal parity) := by
  have h := congrArg Matrix.transpose (local_parity m.1)
  simp only [transpose_mul, transpose_neg, diagonal_transpose] at h
  unfold maj0
  split <;> simp only [mul_add, add_mul, sub_mul, mul_sub, h, local_parity] <;> abel

theorem maj0_orthogonal (m : Leg) : (maj0 m)ᵀ * maj0 m = 1 := by
  obtain ⟨s, r⟩ := m
  have h : lower s * lower s = 0 := by
    have e := local_car s s
    ext a b
    exact add_self_eq_zero.mp (congrArg (fun A : Atom => A a b) e)
  have ht : (lower s)ᵀ * (lower s)ᵀ = 0 := by simpa using congrArg Matrix.transpose h
  cases r <;> simp only [maj0, Bool.false_eq_true, ↓reduceIte, transpose_add, transpose_sub,
    transpose_transpose, mul_sub, mul_add, add_mul, sub_mul, h, ht]
  all_goals simpa [add_comm] using (show lower s * (lower s)ᵀ +
    (lower s)ᵀ * lower s = 1 by simpa using local_mixed s s)

set_option maxHeartbeats 800000 in
theorem maj0_gram (m n : Leg) :
    singlet * ((maj0 m)ᵀ * maj0 n) * singlet =
      if m = n then singlet else 0 := by
  obtain ⟨s, r⟩ := m
  obtain ⟨t, q⟩ := n
  have ha : singlet * (lower s * (lower t)ᵀ) * singlet =
      if s = t then (1/2 : ℝ) • singlet else 0 := by
    rw [eq_sub_of_add_eq (local_mixed s t), mul_sub, sub_mul, singlet_sandwich]
    by_cases h : s = t
    · simp only [h, ↓reduceIte, mul_one, singlet_square]
      module
    · simp [h, Ne.symm h]
  have hb : singlet * ((lower s)ᵀ * (lower t)ᵀ) * singlet = 0 := by
    simpa [mul_assoc] using congrArg Matrix.transpose (lower_sandwich t s)
  cases r <;> cases q <;> by_cases h : s = t <;>
    simp only [maj0, Bool.false_eq_true, ↓reduceIte, transpose_add, transpose_sub,
      transpose_transpose, mul_sub, sub_mul, add_mul, mul_add, ha, hb,
      singlet_sandwich, lower_sandwich] <;>
    simp [h] <;> module

variable {V : Type} [Fintype V] (o : V → ℕ)

def maj (i : V) (m : Leg) : Op V := jw o i * atSite i (maj0 m)

theorem maj_eq (i : V) (m : Leg) :
    maj o i m = if m.2 then (c o i m.1)ᵀ - c o i m.1 else
      (c o i m.1)ᵀ + c o i m.1 := by
  rw [maj, maj0, c_trans, c]
  split <;> simp [lift_add, lift_sub, mul_add, mul_sub]

theorem maj_trans (i : V) (m : Leg) :
    (maj o i m)ᵀ = jw o i * atSite i (maj0 m)ᵀ := by
  rw [maj, transpose_mul, lift_transpose, jw_trans, jw_here]

theorem maj_sign (i : V) (m : Leg) :
    (maj o i m)ᵀ = (-phase m) • maj o i m := by
  rw [maj_eq, phase]
  split <;> simp
  abel

@[simp] theorem maj_norm (i : V) (m : Leg) :
    (maj o i m)ᵀ * maj o i m = 1 := by
  rw [maj_trans, maj, left_string, maj0_orthogonal, lift_one]

theorem maj_gram (i : V) (m n : Leg) :
    P i * ((maj o i m)ᵀ * maj o i n) * P i =
      if m = n then P i else 0 := by
  rw [P, maj_trans, maj, left_string, ← lift_mul, ← lift_mul, maj0_gram]
  split <;> simp

theorem maj_swap (ho : Function.Injective o) {i j : V} (h : i ≠ j) (m n : Leg) :
    maj o i m * maj o j n = -(maj o j n * maj o i m) :=
  odd_different o ho h _ _ (maj0_odd m) (maj0_odd n)

theorem maj_even {i j : V} (h : i ≠ j) {A : Atom} (ha : EvenLocal A) (m : Leg) :
    atSite i A * maj o j m = maj o j m * atSite i A := by
  rw [maj, ← mul_assoc, ← jw_even o j i ha, mul_assoc, disjoint_sites h, mul_assoc]

theorem maj_flip (i : V) (m : Leg) :
    Q i * maj o i m + maj o i m * Q i = maj o i m := by
  rw [maj_eq]
  split
  · rw [mul_sub, sub_mul, sub_add_sub_comm, Q_flip, Q_flip_trans]
  · rw [mul_add, add_mul, add_add_add_comm, Q_flip, Q_flip_trans]

end Kondo
