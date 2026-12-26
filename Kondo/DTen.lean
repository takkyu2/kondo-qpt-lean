module

public import Kondo.LegSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}

def Kforce (s : Bool) : Atom := comm (lower s) exchange

def Kspin (s : Bool) : Atom := comm (locZ * lower s) exchange

def torque : Atom := comm locZ exchange

def Kcost (s : Bool) :=
  (((3:ℕ):ℝ)/((16:ℕ):ℝ):ℝ) • (1 : Atom) - (1/((2:ℕ):ℝ):ℝ) • exchange +
    (signBit s/((4:ℕ):ℝ)) • (locZ * charge)

theorem Kforce_eq (s : Bool) : localForce 1 0 s = Kforce s := by
  simp [Kforce,localForce,vertex]

theorem Kforce_matrix (s : Bool) :
    Kforce s = (1/4:ℝ) •
      (if s then E 5 3 - E 4 1 + (E 2 6 - E 0 7) + (2:ℝ) • (E 4 0 + E 1 7)
       else E 4 2 - E 5 0 + (E 1 6 - E 3 7) + (2:ℝ) • (E 5 1 - E 0 6)) := by
  rw [Kforce,comm,exchange_split,charge_square]
  cases s <;> simp +decide [lower,singlet,sub_mul,mul_sub,mul_add,add_mul,E_mul] <;> module

theorem Kspin_matrix (s : Bool) :
    Kspin s = (1/8:ℝ) •
      (if s then -E 5 3 - E 4 1 + (E 0 7 + E 2 6) + (2:ℝ) • (E 4 0 - E 1 7)
       else E 4 2 + E 5 0 + (E 1 6 + E 3 7) - (2:ℝ) • (E 5 1 + E 0 6)) := by
  rw [Kspin,comm,exchange_split,charge_square,z_diag]
  cases s <;> simp +decide [lower,singlet,sub_mul,mul_sub,mul_add,add_mul,E_mul] <;> module

theorem Kforce_gram (s : Bool) : anti (Kforce s)ᵀ (Kforce s) = Kcost s := by
  rw [Kforce_matrix,Kcost,exchange_split,charge_square,z_diag,identity8]
  cases s <;> simp +decide [anti,charge,singlet,transpose_add,transpose_sub,sub_mul,
    mul_sub,mul_add,add_mul,E_mul] <;> module

theorem Kspin_gram (s : Bool) : anti (Kspin s)ᵀ (Kspin s) = (1/4:ℝ) • Kcost s := by
  rw [Kspin_matrix,Kcost,exchange_split,charge_square,z_diag,identity8]
  cases s <;> simp +decide [anti,charge,singlet,transpose_add,transpose_sub,sub_mul,
    mul_sub,mul_add,add_mul,E_mul] <;> module

theorem torque_matrix : torque = (1/2:ℝ) • (E 1 0 - E 0 1) := by
  rw [torque,comm,exchange_split,charge_square,z_diag]
  simp +decide [singlet,sub_mul,mul_sub,mul_add,add_mul,E_mul]
  module

theorem torque_gram : torqueᵀ * torque =
    (1/8:ℝ) • (1 - charge * charge - (4:ℝ) • (elZ * locZ)) := by
  rw [torque_matrix,charge_square,z_diag,identity8]
  simp +decide [elZ,lower,transpose_add,transpose_sub,sub_mul,mul_sub,mul_add,add_mul,E_mul]
  module

end Kondo
