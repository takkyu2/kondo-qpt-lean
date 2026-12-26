module

public import Kondo.MaxMix

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V}
  {A : Op V} {X : Atom} {η : V → ℝ} {i : V}

def legEval (A : Op V) (i : V) : Atom →ₗ[ℝ] ℝ where
  toFun Y := vacEval V (Aᵀ * atSite i Y * A)
  map_add' X Y := by rw [lift_add,mul_add,add_mul,map_add]
  map_smul' t X := by simp [lift_smul]

theorem legEval_apply (A : Op V) (i : V) (Y : Atom) :
    legEval A i Y = vacEval V (Aᵀ * atSite i Y * A) := rfl

theorem legEval_one (A : Op V) (i : V) : legEval A i 1 = vacNorm A ^ 2 := by
  rw [legEval_apply,lift_one,mul_one,vnorm_sq]

theorem legEval_trans (A : Op V) (i : V) (Y : Atom) :
    legEval A i Yᵀ = legEval A i Y := by
  rw [legEval_apply,legEval_apply,← (vac_state V).2.1 (Aᵀ * atSite i Y * A),
    transpose_mul,transpose_mul,transpose_transpose,lift_transpose,mul_assoc]

theorem legEval_cyclic (hx : Generator X) (hη : η i ≠ 0)
    (ha : Commute A (weighted η X)) (ht : Commute A (weighted η Xᵀ)) :
    Cyclic (legEval A i) X := by
  have hL : block 0 * Aᵀ * weighted η X = 0 := by
    have he : weighted η Xᵀ * (A * block 0) = 0 := by
      rw [← mul_assoc,ht.symm.eq,mul_assoc,weighted_ann hx.transpose,mul_zero]
    simpa only [transpose_mul,weighted_trans,transpose_transpose,block_trans,transpose_zero]
      using congrArg Matrix.transpose he
  have hR : weighted η X * A * block 0 = 0 := by
    rw [ha.symm.eq,mul_assoc,weighted_ann hx,mul_zero]
  intro Y
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hη
  rw [mul_zero,← map_sub,legEval_apply,← smul_eq_mul,← map_smul,
    ← smul_mul_assoc,← mul_smul_comm]
  have he : vacEval V (Aᵀ * comm (weighted η X) (atSite i Y) * A) = 0 := by
    have hl : vacEval V (Aᵀ * (weighted η X * atSite i Y) * A) = 0 := by
      rw [← eval_left, ← mul_assoc,← mul_assoc,← mul_assoc,hL,zero_mul,zero_mul,map_zero]
    have hr : vacEval V (Aᵀ * (atSite i Y * weighted η X) * A) = 0 := by
      rw [← eval_right,mul_assoc,mul_assoc,mul_assoc,← mul_assoc (weighted η X),hR,mul_zero,mul_zero,map_zero]
    rw [comm,mul_sub,sub_mul,map_sub,hl,hr,sub_self]
  rw [weighted_local] at he
  exact he

theorem Scalar.local_spin (h : Scalar η A) (i : V) : Cyclic (legEval A i) plus := by
  apply legEval_cyclic (η := 1) ⟨even_plus,plus_P,P_plus⟩ one_ne_zero
  · rw [weighted_one]; exact h.1.2.1
  · rw [weighted_one,← total_trans]; exact h.1.2.2

theorem Scalar.reduced (hη : η i ≠ 0) (h : Scalar η A)
    {p : Tag} (hn : p ≠ 0) (ha : partAt i p * A = A) (Y : Atom) :
    legEval A i Y = meanOn p Y * vacNorm A ^ 2 := by
  have hp := legEval_cyclic pair_generator hη h.2.1 h.2.2
  have hs (D : Atom) : legEval A i (D * part p) = legEval A i D := by
    rw [legEval_apply,legEval_apply,lift_mul,mul_assoc,mul_assoc,
      show atSite i (part p) * A = A from ha,mul_assoc]
  rw [maximally_mixed (h.local_spin i) hp (legEval_trans _ _) hn hs,legEval_one]

/-- A pure scalar acts on one occupied leg exactly as the normalized trace.
The outside may carry arbitrary entanglement. -/
theorem Pure.reduced (ho : Function.Injective o) (hη : η i ≠ 0) (h : Pure o I A)
    (ha : Scalar η A) (hi : I i ≠ 0) {Y : Atom} (hy : EvenLocal Y) :
    Aᵀ * atSite i Y * A = meanOn (I i) Y • (Aᵀ * A) := by
  have ht := h.gram ho h (Inside.site ho hy ((active_mem i I).mpr hi))
  rw [← legEval_apply,ha.reduced hη hi (h.dst i hi)] at ht
  rw [ht,h.isometry ho,smul_smul]

end Kondo
