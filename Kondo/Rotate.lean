module

public import Kondo.Graded

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

def bit (a : Orb) : Bool := decide (4 ≤ a.val)
def label (a : Orb) : Tag := if a = 0 then 0 else if bit a then 2 else 1

theorem bit_sign (a : Orb) : signBit (bit a) = -parity a := by
  fin_cases a <;> simp [parity, signBit, bit]

theorem E_grade (a b : Orb) : Graded (bit a ^^ bit b) (E a b) := by
  ext x y
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases hx : x = a
  · subst x
    by_cases hy : y = b
    · subst y
      rw [sign_xor, bit_sign, bit_sign]
      linear_combination -parity a * (E a b a b) * local_parity_sq b
    · simp [E, Ne.symm hy]
  · simp [E, Ne.symm hx]

def normal : ℝ := Real.sqrt (1/2)
def changeBasis : Atom :=
  normal • (E 0 0 + E 0 1 - E 1 0 + E 1 1) +
    E 2 2 + E 3 3 + E 4 4 + E 5 5 + E 6 6 + E 7 7

theorem normal_sq : normal * normal = 1/2 := by
  rw [← sq, normal, Real.sq_sqrt (by norm_num)]

set_option maxHeartbeats 800000 in
theorem change_iso : changeBasisᵀ * changeBasis = 1 := by
  rw [identity8]
  simp +decide [changeBasis, transpose_add, transpose_sub, mul_add, add_mul,
    sub_mul, mul_sub, E_mul, smul_add, smul_sub, smul_smul, normal_sq]
  module

theorem change_coiso : changeBasis * changeBasisᵀ = 1 :=
  mul_eq_one_comm.mp change_iso

theorem change_even : Graded false changeBasis := by
  apply even_graded
  rw [EvenLocal, parityQ, charge_square, sub_mul, mul_sub, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm]
  simp +decide [changeBasis, mul_add, add_mul, mul_sub, sub_mul, E_mul]

def unit (a b : Orb) : Atom := changeBasis * E a b * changeBasisᵀ

theorem unit_grade (a b : Orb) : Graded (bit a ^^ bit b) (unit a b) := by
  simpa [unit] using (change_even.mul (E_grade a b)).mul change_even.transpose

@[simp] theorem unit_trans (a b : Orb) : (unit a b)ᵀ = unit b a := by
  simp [unit, mul_assoc]

theorem unit_mul (a b c d : Orb) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  unfold unit
  simp only [mul_assoc, ← mul_assoc changeBasisᵀ changeBasis, change_iso, one_mul]
  rw [← mul_assoc (E a b), E_mul]
  split <;> simp

@[simp] theorem unit_zero : unit 0 0 = singlet := by
  simp +decide [unit, changeBasis, singlet, transpose_add, transpose_sub, mul_add, add_mul,
    sub_mul, mul_sub, E_mul, smul_add, smul_sub, smul_smul, normal_sq]
  module

theorem unit_complete : ∑ a, unit a a = 1 := by
  rw [show (∑ a, unit a a) = changeBasis * (∑ a, E a a) * changeBasisᵀ by
    simp only [unit, Finset.mul_sum, Finset.sum_mul]]
  have he : (∑ a, E a a) = 1 := Matrix.sum_single_one
  rw [he, mul_one, change_coiso]

end Kondo
