module

public import Kondo.Rotate

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem partQ_change : charge * charge * changeBasis = changeBasis * (charge * charge) := by
  simp +decide [changeBasis, charge_square, mul_add, add_mul, sub_mul, mul_sub, E_mul]

theorem label_z (a : Orb) : label a = 0 ↔ a = 0 := by
  fin_cases a <;> decide

theorem label_t (a : Orb) : label a = 1 ↔ a ≠ 0 ∧ bit a = false := by
  fin_cases a <;> decide

theorem label_q (a : Orb) : label a = 2 ↔ bit a = true := by
  fin_cases a <;> decide

theorem singlet_unit (a b : Orb) :
    singlet * unit a b = if a = 0 then unit a b else 0 := by
  rw [← unit_zero, unit_mul]
  by_cases he : a = 0 <;> simp [he, eq_comm]

theorem Q_unit (a b : Orb) :
    (charge * charge) * unit a b = if bit a then unit a b else 0 := by
  have he : charge * charge * E a b = if bit a then E a b else 0 := by
    fin_cases a <;> simp +decide [charge_square, E_mul, add_mul]
  rw [unit, ← mul_assoc, ← mul_assoc, partQ_change, mul_assoc changeBasis, he]
  split <;> simp

theorem part_unit (a b : Orb) (p : Tag) :
    part p * unit a b = if label a = p then unit a b else 0 := by
  have h0 : part 0 = singlet := rfl
  have h1 : part 1 = 1 - singlet - charge * charge := rfl
  have h2 : part 2 = charge * charge := rfl
  fin_cases p
  · change part 0 * unit a b = if label a = 0 then _ else _
    simp only [h0, label_z, singlet_unit]
  · change part 1 * unit a b = if label a = 1 then _ else _
    simp only [h1, sub_mul, one_mul, singlet_unit, Q_unit, label_t]
    by_cases ha : a = 0
    · subst a; simp [bit]
    · cases bit a <;> simp [ha]
  · change part 2 * unit a b = if label a = 2 then _ else _
    simp only [h2, label_q, Q_unit]

theorem unit_part (a b : Orb) (p : Tag) :
    unit a b * part p = if label b = p then unit a b else 0 := by
  simpa only [transpose_mul, transpose_zero, part_trans, unit_trans,
    apply_ite Matrix.transpose] using congrArg Matrix.transpose (part_unit b a p)

variable {V : Type} [Fintype V]
def cell (x : Config V) : Op V := tensorOp fun i => unit (x i) (x i)

@[simp] theorem cell_zero : cell (0 : Config V) = block 0 := by
  simp [cell, block]; rfl

@[simp] theorem cell_sum : ∑ x : Config V, cell x = 1 :=
  tensor_resolution (fun a => unit a a) unit_complete

@[simp] theorem cell_trans (x : Config V) : (cell x)ᵀ = cell x := by simp [cell]

theorem cell_mul (x y : Config V) : cell x * cell y = if x = y then cell x else 0 := by
  rw [cell, cell, tensorOp_mul]
  by_cases he : x = y
  · subst y
    simp [unit_mul]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    simp only [he, ↓reduceIte]
    exact tensorOp_zero (i := i) (by simp [unit_mul, hi])

def tags (x : Config V) : Pattern V := fun i => label (x i)

theorem block_cell (I : Pattern V) (x : Config V) :
    block I * cell x = if tags x = I then cell x else 0 := by
  rw [block, cell, tensorOp_mul]
  by_cases he : tags x = I
  · subst I
    simp [part_unit,tags]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    simp only [he, ↓reduceIte]
    exact tensorOp_zero (i := i) (by simp [part_unit, show label (x i) ≠ I i from hi])

end Kondo
