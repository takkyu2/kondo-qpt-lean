module

public import Kondo.Transform

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A B : Op V}

theorem vnorm_vac (A : Op V) : vacNorm (A * block 0) = vacNorm A :=
  vnorm_eq (by rw [mul_assoc,block_sq])

theorem vnorm_zero_iff : vacNorm A = 0 ↔ A * block 0 = 0 := by
  constructor
  · intro h
    have hv : vacEval V (Aᵀ * A) = 0 := by rw [← vnorm_sq,h,zero_pow (by decide : 2 ≠ 0)]
    apply mat_vanish
    rw [transpose_mul, block_trans, mul_assoc, ← mul_assoc Aᵀ, ← mul_assoc,
      vac_compress, hv, zero_smul]
  · intro h
    rw [← vnorm_vac A,h,vnorm_zero]

theorem vnorm_pos (h : A * block 0 = A) (hn : A ≠ 0) : 0 < vacNorm A :=
  lt_of_le_of_ne (vnorm_nn _) fun hh => hn (h.symm.trans (vnorm_zero_iff.mp hh.symm))

theorem vnorm_cs (A B : Op V) : |vacEval V (Aᵀ * B)| ≤ vacNorm A * vacNorm B := by
  apply le_of_sq_le_sq _ (mul_nonneg (vnorm_nn _) (vnorm_nn _))
  rw [sq_abs, mul_pow, vnorm_sq, vnorm_sq]
  exact (vac_state V).cs A B

def gaugeSum (w : Pattern V → ℝ) (A : Op V) : ℝ :=
  ∑ I, w I * vacNorm (block I * A)

def powerSum (w : Pattern V → ℝ) (g u : ℝ) (A : Op V) : ℝ :=
  gaugeSum (fun I => level I g u * w I) A

def ColumnBound (w : Pattern V → ℝ) (b : ℝ) (R : Op V) : Prop :=
  ∀ (I : Pattern V) (A : Op V), block I * A = A →
    gaugeSum w (R * A) ≤ b * cost I * w I * vacNorm A

variable {w : Pattern V → ℝ} {b : ℝ}

theorem gauge_nn (hw : ∀ I, 0 ≤ w I) (A : Op V) : 0 ≤ gaugeSum w A :=
  sum_nonneg fun I _ => mul_nonneg (hw I) (vnorm_nn _)

theorem gauge_col (w : Pattern V → ℝ) {I : Pattern V} (h : block I * A = A) :
    gaugeSum w A = w I * vacNorm A := by
  unfold gaugeSum
  rw [sum_eq_single I]
  · rw [h]
  · intro J _ hj
    conv_lhs => rhs; arg 1; rhs; rw [← h]
    rw [← mul_assoc, block_orth hj, zero_mul, vnorm_zero, mul_zero]
  · simp

@[simp] theorem gauge_zero (w : Pattern V → ℝ) : gaugeSum w 0 = 0 := by simp [gaugeSum]

theorem gauge_scale (w : Pattern V → ℝ) (t : ℝ) (A : Op V) :
    gaugeSum w (t • A) = |t| * gaugeSum w A := by
  simp only [gaugeSum, mul_smul_comm, vnorm_smul, Finset.mul_sum]
  exact sum_congr rfl fun I _ => mul_left_comm _ _ _

theorem gauge_add (hw : ∀ I, 0 ≤ w I) (A B : Op V) :
    gaugeSum w (A+B) ≤ gaugeSum w A + gaugeSum w B := by
  unfold gaugeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← mul_add, mul_add (block I)]
  exact mul_le_mul_of_nonneg_left (vnorm_add (block I * A) (block I * B)) (hw I)

theorem gauge_sum (hw : ∀ I, 0 ≤ w I) {D : Type} (s : Finset D) (f : D → Op V) :
    gaugeSum w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gaugeSum w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (gauge_add hw _ _).trans (by gcongr)

theorem ColumnBound.total (hw : ∀ I, 0 ≤ w I) (hc : ColumnBound w b B) (A : Op V) :
    gaugeSum w (B * A) ≤ ∑ I, b * cost I * w I * vacNorm (block I * A) := by
  have he : B * A = ∑ I, B * (block I * A) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, block_sum, one_mul]
  rw [he]
  apply (gauge_sum hw _ _).trans
  exact sum_le_sum fun I _ => hc I _ (by rw [← mul_assoc, block_sq])

end Kondo
