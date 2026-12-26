module

public import Kondo.Rotations

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

/-- Generators that can be moved cyclically in the functional. -/
def Cyclic (F : Atom →ₗ[ℝ] ℝ) (X : Atom) : Prop := ∀ Y, F (X*Y) = F (Y*X)

variable {F : Atom →ₗ[ℝ] ℝ} {A B : Atom}

theorem Cyclic.mul (ha : Cyclic F A) (hb : Cyclic F B) : Cyclic F (A*B) := by
  intro Y
  rw [mul_assoc,ha,mul_assoc B Y,hb,mul_assoc]

theorem Cyclic.smul (ha : Cyclic F A) (t : ℝ) : Cyclic F (t • A) := by
  intro Y
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,ha]

theorem Cyclic.transpose (ha : Cyclic F A) (ht : ∀ Y, F Yᵀ = F Y) : Cyclic F Aᵀ := by
  intro Y
  rw [← ht,transpose_mul,transpose_transpose,← ha,← ht (Y * Aᵀ),transpose_mul,transpose_transpose]

/-- A single row of matrix units generates the trace identity in a multiplet.
The distinguished states are the highest weight triplet and the empty spin-up site. -/
def headOrb : Tag → Orb := ![0,2,4]

theorem unit_kept (a b : Orb) (ha : 1 < a.val) (hb : 1 < b.val) :
    unit a b = E a b := by
  have hl : changeBasis * E a b = E a b := by
    revert ha
    fin_cases a <;> intro ha <;> first | contradiction | simp +decide [changeBasis,add_mul,sub_mul,E_mul]
  have hr : changeBasis * E b a = E b a := by
    revert hb
    fin_cases b <;> intro hb <;> first | contradiction | simp +decide [changeBasis,add_mul,sub_mul,E_mul]
  rw [unit,hl]
  simpa using congrArg Matrix.transpose hr

theorem unit_23 : (1/2:ℝ) • (plus * plus) = unit 2 3 := by
  rw [unit_kept _ _ (by decide) (by decide)]
  simp +decide [plus,raiseS,raising,add_mul,mul_add,E_mul]
  module

theorem unit_21 : normal • (unit 2 2 * plus) = unit 2 1 := by
  rw [unit_kept _ _ (by decide) (by decide)]
  simp +decide [unit,changeBasis,plus,raiseS,raising,add_mul,sub_mul,mul_sub,mul_add,E_mul,
    smul_add]

theorem unit_45 : pairUpᵀ * pairUp * plus = unit 4 5 := by
  rw [unit_kept _ _ (by decide) (by decide)]
  simp +decide [pairUp,plus,raiseS,raising,add_mul,mul_add,E_mul]

theorem unit_46 : unit 4 4 * pairUpᵀ = unit 4 6 := by
  rw [unit_kept _ _ (by decide) (by decide),unit_kept _ _ (by decide) (by decide)]
  simp +decide [pairUp,mul_add,E_mul]

theorem unit_47 : unit 4 5 * pairUpᵀ = unit 4 7 := by
  rw [unit_kept _ _ (by decide) (by decide),unit_kept _ _ (by decide) (by decide)]
  simp +decide [pairUp,mul_add,E_mul]

theorem Cyclic.diag {a b : Orb} (h : Cyclic F (unit a b)) (ht : ∀ Y, F Yᵀ = F Y) :
    Cyclic F (unit a a) := by
  have hh := h.mul (h.transpose ht)
  rwa [unit_trans,unit_mul,ite_eq_left rfl] at hh

theorem cyclic_row (hp : Cyclic F plus) (he : Cyclic F pairUp)
    (ht : ∀ Y, F Yᵀ = F Y) {p : Tag} (hn : p ≠ 0) {a : Orb} (ha : label a = p) :
    Cyclic F (unit (headOrb p) a) := by
  have h23 : Cyclic F (unit 2 3) := unit_23 ▸ (hp.mul hp).smul (1/2)
  have h22 := h23.diag ht
  have h21 : Cyclic F (unit 2 1) := unit_21 ▸ (h22.mul hp).smul normal
  have h45 : Cyclic F (unit 4 5) := unit_45 ▸ ((he.transpose ht).mul he).mul hp
  have h44 := h45.diag ht
  have h46 : Cyclic F (unit 4 6) := unit_46 ▸ h44.mul (he.transpose ht)
  have h47 : Cyclic F (unit 4 7) := unit_47 ▸ h45.mul (he.transpose ht)
  subst p
  fin_cases a
  · exact (hn rfl).elim
  · exact h21
  · exact h22
  · exact h23
  · exact h44
  · exact h45
  · exact h46
  · exact h47

end Kondo
