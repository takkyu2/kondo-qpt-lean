module

public import Kondo.Occupy
public import Kondo.SpinFrame

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


theorem spinZ_expand : spinZ = E 0 0 + E 2 2 - E 1 1 - E 3 3 := by
  simp +decide [spinZ,lower,mul_sub,sub_mul,add_mul,mul_add,E_mul]
  abel

theorem spinZ_P : spinZ * singlet = unit 1 0 := by
  simp +decide [spinZ_expand,singlet,unit,changeBasis,add_mul,mul_add,sub_mul,mul_sub,smul_add,smul_sub,
    E_mul,smul_smul,normal_sq]
  module

theorem raiseC_P : raiseC * singlet = (-normal) • unit 2 0 := by
  simp +decide [raising,singlet,unit,changeBasis,add_mul,mul_add,sub_mul,mul_sub,
    E_mul,smul_smul,normal_sq]
  module

theorem lowerC_P : raiseCᵀ * singlet = normal • unit 3 0 := by
  simp +decide [raising,singlet,unit,changeBasis,add_mul,mul_add,sub_mul,mul_sub,
    E_mul,smul_smul,normal_sq]

theorem eta_cap_Q (h : i ≠ j) : etaCap i j * Q i = etaCap i j := by
  rw [eta_expand,Q]
  simp +decide only [add_mul,duo_left h,charge_square,pairUp,transpose_add,E_trans,
    mul_add,E_mul,↓reduceIte,add_zero,zero_add]

theorem eta_cap_Q' (h : i ≠ j) : etaCap i j * Q j = etaCap i j := by
  rw [eta_cap_swap h,eta_cap_Q h.symm]

theorem eta_cap_QQ (h : i ≠ j) : etaCap i j * (Q i * Q j) = etaCap i j := by
  rw [← mul_assoc,eta_cap_Q h,eta_cap_Q' h]

theorem bond_spin (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j = 1 - Q i * Q j + (2:ℝ) • etaCap i j -
    duo i j spinZ spinZ - (2:ℝ) • (duo i j raiseC raiseCᵀ + duo i j raiseCᵀ raiseC) := by
  rw [eta_identity,bond_square ho h]
  simp only [duo]
  module

theorem bond_square_Q (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j * Q i = Q i * occ j + (2:ℝ) • etaCap i j := by
  have hz : spinZ * (charge * charge) = 0 := by
    simp +decide [spinZ_expand,charge_square,add_mul,mul_add,sub_mul,E_mul]
  have hr : raiseC * (charge * charge) = 0 := by
    simp +decide [raising,charge_square,add_mul,mul_add,E_mul]
  have hl : raiseCᵀ * (charge * charge) = 0 := by
    simp +decide [raising,charge_square,add_mul,mul_add,E_mul]
  rw [bond_spin ho h,sub_mul,sub_mul,add_mul,sub_mul,one_mul,
    keep_mul (Q_comm h) (Q_sq i),smul_mul_assoc,eta_cap_Q h,smul_mul_assoc,
    add_mul,occ,mul_sub,mul_one]
  simp only [Q,duo_left h,hz,hr,hl,duo_zero,add_zero,smul_zero,sub_zero]

theorem bond_square_QQ (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j * (Q i * Q j) = (2:ℝ) • etaCap i j := by
  rw [← mul_assoc,bond_square_Q ho h,add_mul,mul_assoc,occ_Q,
    mul_zero,zero_add,smul_mul_assoc,eta_cap_Q' h]

theorem bond_square_QS (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j * (Q i * occ j) = Q i * occ j := by
  rw [occ,mul_sub,mul_one,mul_sub,bond_square_QQ ho h,bond_square_Q ho h,add_sub_cancel_right,
    occ,mul_sub,mul_one]

theorem bond_square_PP (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j * (P i * P j) = P i * P j + tripVector i j := by
  have he : etaCap i j * P i = 0 := by
    rw [← eta_cap_Q h,mul_assoc,QP,mul_zero]
  have hq : Q i * Q j * P i = 0 := by
    rw [Q_comm h, mul_assoc,QP,mul_zero]
  rw [bond_spin ho h,sub_mul,sub_mul,add_mul,sub_mul,one_mul,← mul_assoc (Q i * Q j),hq,
    zero_mul,sub_zero,smul_mul_assoc,← mul_assoc (etaCap i j),he,zero_mul,smul_zero,
    add_zero,smul_mul_assoc,add_mul,trip_expand]
  change duo i j singlet singlet - duo i j spinZ spinZ * duo i j singlet singlet -
    (2:ℝ) • (duo i j raiseC raiseCᵀ * duo i j singlet singlet +
      duo i j raiseCᵀ raiseC * duo i j singlet singlet) = _
  simp only [duo_mul h,spinZ_P,raiseC_P,lowerC_P,duo_smul,duo_smul',smul_smul,
    mul_neg,neg_mul,normal_sq]
  simp only [P,duo]
  module

end Kondo
