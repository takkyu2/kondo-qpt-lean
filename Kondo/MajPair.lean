module

public import Kondo.Marginal
public import Kondo.Star

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo


def mGram (Y : Atom) (m n : Leg) : Atom := (maj0 m)ᵀ * Y * maj0 n

theorem mGram_even {Y : Atom} (hY : EvenLocal Y) (m n : Leg) :
    EvenLocal (mGram Y m n) := by
  have hh (l : Leg) : Graded true (maj0 l) := by
    simp only [Graded,sign_true,neg_smul,one_smul,maj0_odd]
  simpa [Graded, EvenLocal,mGram] using
    (((hh m).transpose.mul (even_graded hY)).mul (hh n))

theorem even_id : EvenLocal 1 := by simp [EvenLocal]

theorem maj0_sign (m : Leg) : (maj0 m)ᵀ = (-phase m) • maj0 m := by
  rw [maj0, phase]
  split <;> simp
  abel

theorem mGram_diag (m : Leg) : mGram 1 m m = 1 := by
  rw [mGram,mul_one,maj0_orthogonal]

set_option maxHeartbeats 1800000 in
theorem mean_mGram (a : Tag) (m n : Leg) : meanOn a (mGram 1 m n) =
    if m = n then 1 else 0 := by
  split
  · subst n
    rw [mGram_diag,meanOn,mul_one,div_self (dimension_pos a).ne']
  · rename_i h
    rw [meanOn]
    suffices trace (part a * mGram 1 m n) = 0 by rw [this,zero_div]
    obtain ⟨s,r⟩ := m
    obtain ⟨t,q⟩ := n
    cases s <;> cases t <;> cases r <;> cases q <;> try contradiction
    all_goals
      fin_cases a <;>
        simp +decide [part,mGram,maj0,charge_square,lower,singlet,mul_sub,sub_mul,
          mul_add,add_mul,E_mul,trace_add,trace_sub,trace_smul,E_trace]
    all_goals norm_num

theorem maj0_flip (m : Leg) : charge * charge * maj0 m + maj0 m * (charge * charge) =
    maj0 m := by
  have ht : charge * charge * (lower m.1)ᵀ +
      (lower m.1)ᵀ * (charge * charge) = (lower m.1)ᵀ := by
    simpa [add_comm] using congrArg Matrix.transpose (lower_flip m.1)
  rw [maj0]
  split
  · rw [mul_sub,sub_mul,sub_add_sub_comm,ht,lower_flip]
  · rw [mul_add,add_mul,add_add_add_comm,ht,lower_flip]

theorem mGram_singlet_Q (m n : Leg) :
    mGram singlet m n * (charge * charge) = mGram singlet m n := by
  rw [mGram,mul_assoc,eq_sub_of_add_eq' (maj0_flip n),mul_sub,
    ← mul_assoc, mul_assoc _ singlet (charge * charge), ← mul_assoc singlet, singlet_charge,zero_mul,mul_zero,zero_mul,sub_zero]

theorem mGram_trans (m n : Leg) : (mGram singlet m n)ᵀ = mGram singlet n m := by
  simp [mGram,mul_assoc]

theorem Q_mGram_singlet (m n : Leg) :
    charge * charge * mGram singlet m n = mGram singlet m n := by
  simpa [mGram_trans] using congrArg Matrix.transpose (mGram_singlet_Q n m)

theorem singlet_mGram_singlet (m n : Leg) :
    singlet * mGram singlet m n = 0 := by
  rw [← Q_mGram_singlet m n,← mul_assoc,← mul_assoc,singlet_charge,zero_mul,zero_mul]

theorem trace_mGram (m n : Leg) : trace (mGram singlet m n) =
    if m = n then 1 else 0 := by
  have h : trace singlet = 1 := part_trace 0
  have hm (l : Leg) : maj0 l = (-phase l) • (maj0 l)ᵀ := by
    simpa using congrArg Matrix.transpose (maj0_sign l)
  have heq : trace (mGram singlet m n) =
      trace (singlet * (maj0 n * (maj0 m)ᵀ) * singlet) := by
    rw [trace_mul_comm _ singlet, ← mul_assoc,singlet_square, ← mul_assoc,
      trace_mul_comm,mGram,mul_assoc]
  rw [heq,hm n,maj0_sign m]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,maj0_gram]
  by_cases he : m = n
  · subst n
    simp [phase_sq,h]
  · simp [he,Ne.symm he]

theorem mean_mGram_P (a : Tag) (m n : Leg) :
    meanOn a (mGram singlet m n) =
      if m = n then (if a = 2 then 1/4 else 0) else 0 := by
  rw [meanOn,part_trace]
  fin_cases a <;> norm_num [part,sub_mul,singlet_mGram_singlet,Q_mGram_singlet,trace_mGram]
  split <;> norm_num

set_option maxHeartbeats 1000000 in
theorem mGram_sum : ∑ m : Leg, mGram singlet m m = charge * charge := by
  rw [Fintype.sum_prod_type,charge_square]
  simp +decide [mGram,maj0,lower,singlet,mul_sub,sub_mul,mul_add,
    add_mul,E_mul]
  module

theorem mGram_opp_sum : ∑ m : Leg, mGram singlet (opposite m) (opposite m) =
    charge * charge := by
  rw [← mGram_sum,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [opposite,add_comm]

end Kondo
