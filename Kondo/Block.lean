module

public import Kondo.Tensor

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- Multiplet labels used for the strong-coupling analysis.
0 is the atomic singlet, 1 the full triplet, 2 the four charged states. -/
abbrev Tag := Fin 3
abbrev Pattern (V : Type) := V → Tag

def part : Tag → Atom :=
  ![singlet, 1 - singlet - charge * charge, charge * charge]

def partAt {V : Type} [Fintype V] (i : V) (a : Tag) : Op V := atSite i (part a)

theorem part_sum : ∑ a : Tag, part a = 1 := by
  simp [Tag, part, Fin.sum_univ_succ]

@[simp] theorem part_trans (a : Tag) : (part a)ᵀ = part a := by
  fin_cases a <;> simp [part]

theorem part_mul (a b : Tag) : part a * part b = if a = b then part a else 0 := by
  have hp : singlet * (charge * charge) = 0 := by rw [← mul_assoc, singlet_charge, zero_mul]
  have hq : charge * charge * singlet = 0 := by rw [mul_assoc, charge_singlet, mul_zero]
  have hc : charge * charge * (charge * charge) = charge * charge := by rw [← mul_assoc, charge_cubed]
  fin_cases a <;> fin_cases b <;>
    simp +decide [part, mul_sub, sub_mul, hp, hq, hc, singlet_square]

@[simp] theorem part_sq (a : Tag) : part a * part a = part a := by simp [part_mul]

theorem charge_part (a : Tag) : charge * part a = if a = 2 then charge else 0 := by
  have hc : charge * (charge * charge) = charge := by rw [← mul_assoc, charge_cubed]
  fin_cases a <;> simp +decide [part, mul_sub, charge_singlet, hc]

theorem part_charge (a : Tag) : part a * charge = if a = 2 then charge else 0 := by
  simpa only [transpose_mul, part_trans, charge_trans, apply_ite Matrix.transpose, transpose_zero]
    using congrArg Matrix.transpose (charge_part a)

theorem part_even (a : Tag) : EvenLocal (part a) := by
  unfold EvenLocal
  rw [parityQ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have he : part 2 * part a = part a * part 2 := by
    rw [part_mul, part_mul]
    split <;> simp_all [eq_comm]
  rw [show charge * charge * part a = part a * (charge * charge) from he]

variable {V : Type} [Fintype V]

@[simp] theorem partAt_zero (i : V) : partAt i 0 = P i := rfl
@[simp] theorem partAt_one (i : V) : partAt i 1 = T i := by
  change atSite i (1 - singlet - charge * charge) = _
  rw [lift_sub, lift_sub, lift_one]; rfl
@[simp] theorem partAt_two (i : V) : partAt i 2 = Q i := rfl

def block (I : Pattern V) : Op V := tensorOp (fun i => part (I i))

@[simp] theorem block_sum : ∑ I : Pattern V, block I = 1 :=
  tensor_resolution part part_sum

@[simp] theorem block_trans (I : Pattern V) : (block I)ᵀ = block I := by
  simp [block]

@[simp] theorem block_sq (I : Pattern V) : block I * block I = block I := by
  simp [block, tensorOp_mul]

theorem block_orth {I K : Pattern V} (hne : I ≠ K) : block I * block K = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  rw [block, block, tensorOp_mul]
  exact tensorOp_zero (i := i) (by simp [part_mul, hi])

theorem partAt_block (I : Pattern V) (i : V) (a : Tag) :
    partAt i a * block I = if I i = a then block I else 0 := by
  rw [partAt, block, local_tensor, part_mul]
  by_cases h : I i = a
  · subst a
    simp
  · simp only [h, Ne.symm h, ↓reduceIte]
    exact tensorOp_zero (i := i) (by simp)

theorem block_partAt (I : Pattern V) (i : V) (a : Tag) :
    block I * partAt i a = if I i = a then block I else 0 := by
  simpa only [transpose_mul, block_trans, partAt, lift_transpose, part_trans,
    apply_ite Matrix.transpose, transpose_zero] using congrArg Matrix.transpose (partAt_block I i a)

@[simp] theorem P_block (I : Pattern V) (i : V) :
    P i * block I = if I i = 0 then block I else 0 := partAt_block I i 0

@[simp] theorem T_block (I : Pattern V) (i : V) :
    T i * block I = if I i = 1 then block I else 0 := by
  simpa only [partAt_one] using partAt_block I i 1

@[simp] theorem Q_block (I : Pattern V) (i : V) :
    Q i * block I = if I i = 2 then block I else 0 := partAt_block I i 2

theorem charge_block (I : Pattern V) (i : V) :
    atSite i charge * block I = block I * atSite i charge :=
  tensor_comm _ (by rw [charge_part, part_charge])

theorem totalQ_block (I : Pattern V) :
    totalQ V * block I = block I * totalQ V := by
  simp only [totalQ, Finset.sum_mul, Finset.mul_sum, charge_block]

end Kondo
