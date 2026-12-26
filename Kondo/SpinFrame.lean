module

public import Kondo.Overlap

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def trip : Fin 3 → Orb := ![1,2,3]
def flop : Fin 3 → Orb := ![1,3,2]
def altSign : Fin 3 → ℝ := ![-1,1,1]

theorem trip_inj : Function.Injective trip := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem flop_inj : Function.Injective flop := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide

theorem alt_sq (a : Fin 3) : altSign a * altSign a = 1 := by
  fin_cases a <;> norm_num [altSign]

def spinFrame : Frame (Fin 3) where
  e a b := unit (trip a) (trip b)
  mult a b c d := by simp only [unit_mul,trip_inj.eq_iff]
  trans a b := unit_trans _ _

def dualFrame : Frame (Fin 3) where
  e a b := (altSign a * altSign b) • unit (flop a) (flop b)
  mult a b c d := by
    rw [smul_mul_assoc,mul_smul_comm]
    simp only [unit_mul,flop_inj.eq_iff]
    split
    · rename_i h
      subst c
      rw [smul_smul,← mul_assoc, mul_assoc (altSign a),alt_sq,mul_one]
    · simp
  trans a b := by rw [transpose_smul,unit_trans,mul_comm]

theorem dual_support : dualFrame.support = part 1 := by
  simp only [Frame.support,dualFrame,alt_sq,one_smul,Fin.sum_univ_succ]
  change unit 1 1 + (unit 3 3 + (unit 2 2 + 0)) = _
  rw [unit_kept 3 3 (by decide) (by decide),unit_kept 2 2 (by decide) (by decide)]
  have hs : unit 1 1 = (1/2 : ℝ) • (E 0 0 + E 0 1 + E 1 0 + E 1 1) := by
    simp +decide [unit,changeBasis,add_mul,sub_mul,mul_add,mul_sub,E_mul,smul_smul,normal_sq]
    module
  rw [hs]
  change _ = 1 - singlet - charge * charge
  rw [identity8,singlet,charge_square]
  module

def tripCap (i j : V) : Op V := spinFrame.cap dualFrame i j

theorem trip_many (s : Finset V) (hn : i ∉ s)
    (ha : ∀ j ∈ s, T j * A = A) :
    ∑ j ∈ s, quad A (tripCap i j) ≤ ((s.card:ℝ)+2) * vacNorm A^2 := by
  have he := spinFrame.many dualFrame s hn (A := A) (by
    rw [dual_support]
    intro j hj
    change partAt j 1 * A = A
    rw [partAt_one,ha j hj])
  rw [Fintype.card_fin,Nat.cast_ofNat,show (3:ℝ) + s.card - 1 = s.card+2 by ring] at he
  exact he

def tripVector (i j : V) : Op V :=
  ∑ a : Fin 3, altSign a • duo i j (unit (trip a) 0) (unit (flop a) 0)

theorem trip_outer (h : i ≠ j) :
    tripVector i j * (tripVector i j)ᵀ = tripCap i j := by
  rw [tripVector,transpose_sum,Finset.sum_mul,tripCap,Frame.cap]
  apply sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [transpose_smul,duo_trans h,unit_trans,smul_mul_assoc,mul_smul_comm,smul_smul,
    duo_mul h,unit_mul,↓reduceIte,spinFrame,dualFrame,duo_smul',mul_comm (altSign a) (altSign b)]

theorem trip_expand (i j : V) : tripVector i j =
    -duo i j (unit 1 0) (unit 1 0) +
      (duo i j (unit 2 0) (unit 3 0) + duo i j (unit 3 0) (unit 2 0)) := by
  simp [tripVector,Fin.sum_univ_succ,altSign,trip,flop]

end Kondo
