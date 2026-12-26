module

public import Kondo.CAR

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

def EvenLocal (A : Atom) : Prop := diagonal parity * A = A * diagonal parity

theorem singlet_charge : singlet * charge = 0 := by
  simpa using congrArg Matrix.transpose charge_singlet

theorem evenP : EvenLocal singlet := by
  unfold EvenLocal
  rw [parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    mul_assoc, charge_singlet, ← mul_assoc, singlet_charge, mul_zero, zero_mul]

theorem evenQ : EvenLocal (charge * charge) := by
  unfold EvenLocal
  rw [parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]

theorem evenCharge : EvenLocal charge := by
  unfold EvenLocal
  rw [parityQ, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    mul_assoc]

variable {V : Type} [Fintype V]

theorem site_even_c (o : V → ℕ) {i j : V} (h : i ≠ j) {A : Atom}
    (ha : EvenLocal A) (s : Bool) :
    atSite i A * c o j s = c o j s * atSite i A := by
  rw [c, ← mul_assoc, ← jw_even o j i ha, mul_assoc, disjoint_sites h, mul_assoc]

@[simp] theorem P_sq (i : V) : P i * P i = P i := by
  rw [P, ← lift_mul, singlet_square]

@[simp] theorem Q_sq (i : V) : Q i * Q i = Q i := by
  rw [Q, ← lift_mul, ← mul_assoc, charge_cubed]

@[simp] theorem PQ (i : V) : P i * Q i = 0 := by
  rw [P, Q, ← lift_mul, ← mul_assoc, singlet_charge, zero_mul, lift_zero]

@[simp] theorem QP (i : V) : Q i * P i = 0 := by
  rw [P, Q, ← lift_mul, mul_assoc, charge_singlet, mul_zero, lift_zero]

@[simp] theorem T_sq (i : V) : T i * T i = T i := by
  simp [T, sub_mul, mul_sub]

@[simp] theorem PT (i : V) : P i * T i = 0 := by simp [T, mul_sub]
@[simp] theorem QT (i : V) : Q i * T i = 0 := by simp [T, mul_sub]
@[simp] theorem TP (i : V) : T i * P i = 0 := by simp [T, sub_mul]
@[simp] theorem TQ (i : V) : T i * Q i = 0 := by simp [T, sub_mul]
@[simp] theorem P_trans (i : V) : (P i)ᵀ = P i := by simp [P]
@[simp] theorem Q_trans (i : V) : (Q i)ᵀ = Q i := by simp [Q]
@[simp] theorem T_trans (i : V) : (T i)ᵀ = T i := by simp [T]

theorem complete (i : V) : P i + Q i + T i = 1 := by unfold T; abel

theorem onsite (i : V) (g u : ℝ) :
    atSite i (g • exchange + (u/2) • (charge * charge)) =
      (-3*g/4) • (1 : Op V) + g • T i + (3*g/4+u/2) • Q i := by
  rw [exchange_split, lift_add, lift_smul, lift_smul, lift_sub, lift_smul, lift_sub,
    lift_one, T, P, Q]
  module

theorem number (o : V → ℕ) (i : V) :
    (c o i false)ᵀ * c o i false + (c o i true)ᵀ * c o i true =
      1 + atSite i charge := by
  rw [pair_here, pair_here, ← lift_add, charge_number, lift_add, lift_one]

theorem Q_flip (o : V → ℕ) (i : V) (s : Bool) :
    Q i * c o i s + c o i s * Q i = c o i s := by
  rw [Q, c, ← mul_assoc, ← jw_here, mul_assoc, mul_assoc, ← mul_add, ← lift_mul,
    ← lift_mul, ← lift_add, lower_flip]

theorem Q_flip_trans (o : V → ℕ) (i : V) (s : Bool) :
    Q i * (c o i s)ᵀ + (c o i s)ᵀ * Q i = (c o i s)ᵀ := by
  rw [add_comm]
  simpa using congrArg Matrix.transpose (Q_flip o i s)

variable {ω : Op V →ₗ[ℝ] ℝ}

theorem State.p (h : State ω) (i : V) : 0 ≤ ω (P i) := by simpa using h.2.2 (P i)
theorem State.q (h : State ω) (i : V) : 0 ≤ ω (Q i) := by simpa using h.2.2 (Q i)
theorem State.t (h : State ω) (i : V) : 0 ≤ ω (T i) := by simpa using h.2.2 (T i)

theorem State.mass (h : State ω) (i : V) : ω (P i) + ω (Q i) + ω (T i) = 1 := by
  rw [← map_add, ← map_add, complete, h.1]

theorem State.cs (h : State ω) (A B : Op V) :
    ω (Aᵀ * B) ^ 2 ≤ ω (Aᵀ * A) * ω (Bᵀ * B) := by
  have hba : ω (Bᵀ * A) = ω (Aᵀ * B) := by simpa using h.2.1 (Aᵀ * B)
  have hc (a b : ℝ) : 0 ≤ a^2 * ω (Aᵀ * A) - 2*a*b * ω (Aᵀ * B) + b^2 * ω (Bᵀ * B) := by
    have hx := h.2.2 (a • A - b • B)
    simp only [transpose_sub, transpose_smul, mul_sub, sub_mul, smul_mul_assoc,
      mul_smul_comm, map_sub, map_smul, smul_eq_mul, hba] at hx
    linarith
  rcases (h.2.2 A).eq_or_lt with he | hl
  · have hz : ω (Aᵀ * B) = 0 := by
      by_contra hne
      have hx := hc (ω (Bᵀ * B) + 1) (ω (Aᵀ * B))
      rw [← he] at hx
      have hp := mul_pos (show 0 < ω (Bᵀ * B) + 2 by linarith [h.2.2 B])
        (sq_pos_of_ne_zero hne)
      linarith
    simp [hz, ← he]
  · have hx := hc (ω (Aᵀ * B)) (ω (Aᵀ * A))
    apply le_of_mul_le_mul_left _ hl
    linarith

end Kondo
