module

public import Kondo.Model

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem E_mul (i j k l : Orb) :
    E i j * E k l = if j = k then E i l else 0 := by
  by_cases h : j = k
  · subst k
    simp [E]
  · rw [ite_eq_right h]
    exact Matrix.single_mul_single_of_ne 1 i j k h 1

@[simp] theorem E_trans (i j : Orb) : (E i j)ᵀ = E j i := Matrix.transpose_single _ _ _

theorem identity8 : (1 : Atom) =
    E 0 0 + E 1 1 + E 2 2 + E 3 3 + E 4 4 + E 5 5 + E 6 6 + E 7 7 := by
  have h : (∑ i : Orb, E i i) = 1 := Matrix.sum_single_one
  rw [← h]
  simp [Fin.sum_univ_succ, add_assoc]

set_option maxHeartbeats 800000

theorem local_car (s t : Bool) :
    lower s * lower t + lower t * lower s = 0 := by
  cases s <;> cases t <;>
    simp +decide [lower, mul_add, add_mul, sub_mul, mul_sub, E_mul]

theorem local_mixed (s t : Bool) :
    lower s * (lower t)ᵀ + (lower t)ᵀ * lower s = if s = t then 1 else 0 := by
  rw [identity8]
  cases s <;> cases t <;>
    simp +decide [lower, transpose_add, transpose_sub, mul_add, add_mul, sub_mul,
      mul_sub, E_mul] <;> abel

theorem raising : raiseC = E 2 1 + E 0 3 := by
  simp +decide [raiseC, lower, transpose_add, mul_add, add_mul, mul_sub, E_mul]

theorem charge_square : charge * charge = E 4 4 + E 5 5 + E 6 6 + E 7 7 := by
  simp +decide [charge, mul_add, add_mul, sub_mul, mul_sub, E_mul]
  abel

theorem singlet_square : singlet * singlet = singlet := by
  simp +decide [singlet, mul_add, add_mul, sub_mul, mul_sub,
    E_mul]
  module

/-- Full on-site spectrum including the charge doublets. -/
theorem exchange_split :
    exchange = (1/4 : ℝ) • (1 - charge * charge) - singlet := by
  rw [identity8, charge_square]
  simp +decide [exchange, elZ, locZ, raising, lower, raiseS, singlet, transpose_add,
    transpose_sub, mul_add, add_mul, sub_mul, mul_sub,
    E_mul]
  module

theorem charge_number : (lower false)ᵀ * lower false + (lower true)ᵀ * lower true =
    1 + charge := by
  rw [identity8]
  simp +decide [charge, lower, transpose_add, transpose_sub, mul_add, add_mul, sub_mul,
    mul_sub, E_mul]
  abel

@[simp] theorem charge_trans : chargeᵀ = charge := by simp [charge]
@[simp] theorem singlet_trans : singletᵀ = singlet := by simp [singlet]; abel

theorem charge_cubed : charge * charge * charge = charge := by
  rw [charge_square]
  simp +decide [charge, mul_add, add_mul, mul_sub, E_mul]

theorem charge_singlet : charge * singlet = 0 := by
  simp +decide [charge, singlet, mul_add, add_mul, sub_mul, mul_sub, E_mul]

theorem singlet_sandwich (s t : Bool) :
    singlet * ((lower s)ᵀ * lower t) * singlet =
      if s = t then (1/2 : ℝ) • singlet else 0 := by
  cases s <;> cases t <;>
    simp +decide [lower, singlet, transpose_sub, transpose_add, mul_add, add_mul, mul_sub,
      sub_mul, E_mul] <;> module

theorem lower_sandwich (s t : Bool) : singlet * (lower s * lower t) * singlet = 0 := by
  cases s <;> cases t <;>
    simp +decide [lower, singlet, mul_add, add_mul, mul_sub, sub_mul, E_mul]

theorem lower_flip (s : Bool) :
    charge * charge * lower s + lower s * (charge * charge) = lower s := by
  rw [charge_square]
  cases s <;> simp +decide [lower, mul_add, add_mul, mul_sub, sub_mul, E_mul] <;> abel

theorem parityQ : diagonal parity = (2 : ℝ) • (charge * charge) - 1 := by
  rw [charge_square, identity8]
  have h : diagonal parity = ∑ i : Orb, parity i • E i i := by
    simp [E, Matrix.smul_single, Matrix.sum_single_eq_diagonal]
  rw [h]
  norm_num [Fin.sum_univ_succ, parity]
  module

end Kondo
