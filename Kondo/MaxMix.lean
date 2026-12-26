module

public import Kondo.Cyclic

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem E_trace (a b : Orb) : trace (E a b) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst b; simp [E]
  have he := trace_mul_comm (E a b) (E b b)
  simpa [E_mul,h] using he

theorem unit_trace (a b : Orb) : trace (unit a b) = if b = a then 1 else 0 := by
  rw [unit,trace_mul_cycle,change_iso,one_mul,E_trace]

theorem part_trace (p : Tag) : trace (part p) = ![(1:ℝ),3,4] p := by
  fin_cases p <;> norm_num [part,singlet,charge_square,trace_add,trace_sub,trace_smul,
    E_trace,Orb]

theorem dimension_pos (p : Tag) : 0 < trace (part p) := by
  rw [part_trace]
  fin_cases p <;> norm_num

theorem unit_span (A : Atom) : A = ∑ a, ∑ b, (changeBasisᵀ * A * changeBasis) a b • unit a b := by
  let B := changeBasisᵀ * A * changeBasis
  have he : (∑ a, ∑ b, B a b • unit a b) =
      changeBasis * (∑ a, ∑ b, Matrix.single a b (B a b)) * changeBasisᵀ := by
    simp only [Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [unit,E,← smul_mul_assoc,← mul_smul_comm, Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,← Matrix.matrix_eq_sum_single]
  unfold B
  rw [← mul_assoc,← mul_assoc,change_coiso,one_mul,mul_assoc,change_coiso,mul_one]

def meanOn (p : Tag) (Y : Atom) : ℝ := trace (part p * Y) / trace (part p)

variable {F : Atom →ₗ[ℝ] ℝ} {p : Tag}

theorem cyclic_unit (hp : Cyclic F plus) (he : Cyclic F pairUp)
    (ht : ∀ Y, F Yᵀ = F Y) (hn : p ≠ 0) (hs : ∀ Y, F (Y * part p) = F Y)
    (a b : Orb) :
    F (unit a b) = trace (part p * unit a b) * F (unit (headOrb p) (headOrb p)) := by
  rw [trace_mul_comm,unit_part]
  by_cases hb : label b = p
  · rw [ite_eq_left hb,unit_trace]
    have hd := cyclic_row hp he ht hn hb (unit a (headOrb p))
    rw [unit_mul,unit_mul,ite_eq_left rfl] at hd
    by_cases h : b = a
    · simpa only [ite_eq_left h,one_mul] using hd.symm
    · simpa only [ite_eq_right h,zero_mul,map_zero] using hd.symm
  · have hd := hs (unit a b)
    rw [unit_part,ite_eq_right hb,map_zero] at hd
    rw [← hd,ite_eq_right hb,trace_zero,zero_mul]

theorem cyclic_trace (hp : Cyclic F plus) (he : Cyclic F pairUp)
    (ht : ∀ Y, F Yᵀ = F Y) (hn : p ≠ 0) (hs : ∀ Y, F (Y * part p) = F Y)
    (Y : Atom) :
    F Y = trace (part p * Y) * F (unit (headOrb p) (headOrb p)) := by
  rw [unit_span Y]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,trace_sum,mul_smul_comm,
    trace_smul,Finset.sum_mul]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
    rw [cyclic_unit hp he ht hn hs a b,← mul_assoc]

theorem maximally_mixed (hp : Cyclic F plus) (he : Cyclic F pairUp)
    (ht : ∀ Y, F Yᵀ = F Y) (hn : p ≠ 0) (hs : ∀ Y, F (Y * part p) = F Y)
    (Y : Atom) : F Y = meanOn p Y * F 1 := by
  rw [cyclic_trace hp he ht hn hs Y,cyclic_trace hp he ht hn hs 1,mul_one,meanOn,
    ← mul_assoc,div_mul_cancel₀ _ (dimension_pos p).ne']

end Kondo
