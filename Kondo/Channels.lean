module

public import Kondo.Control

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i : V} {I : Pattern V}
  {A X : Op V} {w : Pattern V → ℝ}

theorem control_projection (hw : Factor w) (i : V) (a : Tag) :
    Control w (partAt i a) 1 := by
  intro B
  rw [one_mul]
  refine sum_le_sum fun J _ => ?_
  rw [← mul_assoc,block_partAt]
  split
  · exact le_rfl
  · rw [zero_mul,vnorm_zero,mul_zero]
    exact mul_nonneg (hw.nn _) (vnorm_nn _)

theorem control_P (hw : Factor w) (i : V) : Control w (P i) 1 :=
  control_projection hw i 0

theorem vnorm_sq_mul (A X : Op V) :
    vacNorm (A * X)^2 = vacEval V (Xᵀ * (Aᵀ * A) * X) := by
  rw [vnorm_sq,transpose_mul,mul_assoc,mul_assoc,mul_assoc]

theorem vnorm_car (h : A*Aᵀ + Aᵀ*A = 1) (X : Op V) :
    vacNorm (A * X) ≤ vacNorm X := by
  apply le_of_sq_le_sq _ (vnorm_nn _)
  have hh : vacNorm (Aᵀ * X)^2 + vacNorm (A * X)^2 = vacNorm X^2 := by
    rw [vnorm_sq_mul, vnorm_sq_mul, transpose_transpose, ← map_add, ← add_mul, ← mul_add, h,
      mul_one, vnorm_sq]
  exact le_of_le_of_eq (le_add_of_nonneg_left (sq_nonneg _)) hh

def Other (i : V) (I : Pattern V) (A : Op V) : Prop :=
  ∀ j, j ≠ i → partAt j (I j) * A = A

theorem Other.single (h : Other i I A) {a : Tag} (ha : partAt i a * A = A) :
    block (Function.update I i a) * A = A := by
  apply recover_block
  intro j
  by_cases hj : j = i
  · simpa [hj]
  rw [Function.update_of_ne hj]
  exact h j hj

theorem Other.project (h : Other i I A) (a : Tag) :
    block (Function.update I i a) * (partAt i a * A) = partAt i a * A := by
  apply Other.single
  · intro j hj
    rw [← mul_assoc,show partAt j (I j) * partAt i a = partAt i a * partAt j (I j)
      from disjoint_sites hj _ _,mul_assoc,h j hj]
  · rw [← mul_assoc,part_at_mul,ite_eq_left rfl]

theorem flat_col (h : block I * A = A) : gaugeSum 1 A = vacNorm A := by
  rw [gauge_col _ h,Pi.one_apply,one_mul]

theorem Other.two (h : Other i I A) (hz : Q i * A = 0) :
    gaugeSum 1 A ≤ Real.sqrt 2 * vacNorm A := by
  have hp : P i * A + T i * A = A := by
    rw [T, sub_mul,hz,sub_zero,sub_mul,one_mul]
    abel
  have hh : vacNorm (P i * A)^2 + vacNorm (T i * A)^2 = vacNorm A^2 := by
    rw [vnorm_sq_mul,vnorm_sq_mul,P_trans,T_trans,P_sq,T_sq, ← map_add,
      mul_assoc,mul_assoc Aᵀ,← mul_add,hp,vnorm_sq]
  have hP := h.project 0
  rw [partAt_zero] at hP
  have ht := h.project 1
  rw [partAt_one] at ht
  calc
    _ = gaugeSum 1 (P i * A + T i * A) := by rw [hp]
    _ ≤ _ := by
      apply (gauge_add (Factor.flat V).nn _ _).trans
      rw [flat_col hP, flat_col ht]
      apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (vnorm_nn _))
      rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
      nlinarith [sq_nonneg (vacNorm (P i * A) - vacNorm (T i * A))]

theorem control_flip (h : A*Aᵀ + Aᵀ*A = 1) (hq : Q i * A + A * Q i = A)
    (hc : ∀ j : V, j ≠ i → ∀ a : Tag, partAt j a * A = A * partAt j a) :
    Control 1 A (Real.sqrt 2) := by
  apply Control.by_col (Factor.flat V)
  intro J X hx
  have ho : Other i J (A * X) := by
    intro j hj
    have he : partAt j (J j) * X = X := by
      conv_lhs => rw [← hx]
      rw [← mul_assoc,partAt_block,ite_eq_left rfl,hx]
    rw [← mul_assoc,hc j hj,mul_assoc,he]
  rw [Pi.one_apply, one_mul]
  have ht := congrArg (fun Y : Op V => Y * X) hq
  change (Q i * A + A * Q i) * X = _ at ht
  rw [add_mul,mul_assoc,mul_assoc] at ht
  have hh : Q i * X = if J i = 2 then X else 0 := by
    conv_lhs => rw [← hx]
    rw [← mul_assoc,Q_block]; split <;> simp [hx]
  rw [hh] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left (vnorm_car h X) (Real.sqrt_nonneg _))
  split at ht
  · exact ho.two (add_right_cancel (ht.trans (zero_add _).symm))
  · rw [mul_zero,add_zero] at ht
    rw [flat_col (ho.single (a := 2) ht)]
    exact le_mul_of_one_le_left (vnorm_nn _) (by
      have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg (2:ℝ)])

theorem control_car (ho : Function.Injective o) (i : V) (s : Bool) :
    Control 1 (c o i s) (Real.sqrt 2) ∧ Control 1 (c o i s)ᵀ (Real.sqrt 2) := by
  have hc := car_mixed o ho i i s s
  rw [ite_eq_left ⟨rfl,rfl⟩] at hc
  constructor
  · exact control_flip hc (Q_flip o i s) fun _ hj a => site_even_c o hj (part_even a) s
  · refine control_flip ?_ (Q_flip_trans o i s) ?_
    · rw [transpose_transpose,add_comm,hc]
    · intro j hj a
      simpa [partAt] using congrArg Matrix.transpose (site_even_c o hj (part_even a) s).symm

end Kondo
