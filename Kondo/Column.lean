module

public import Kondo.Separate
public import Kondo.Simple

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

def vacEval (V : Type) [Fintype V] := expect (vacuum V)

theorem vac_state (V : Type) [Fintype V] : State (vacEval V) := (vac_half V).1

theorem vac_expect (A : Op V) : vacEval V A = (vacuum V ⬝ᵥ A *ᵥ vacuum V) /
    (vacuum V ⬝ᵥ vacuum V) := rfl

@[simp] theorem vacProject (V : Type) [Fintype V] : vacEval V (block 0) = 1 := by
  rw [vac_expect, vacuum_fix, div_self (self_pos (vacuum_ne V)).ne']

@[simp] theorem eval_right (A : Op V) : vacEval V (A * block 0) = vacEval V A := by
  rw [vac_expect, ← mulVec_mulVec, vacuum_fix, vac_expect]

@[simp] theorem eval_left (A : Op V) : vacEval V (block 0 * A) = vacEval V A :=
  (vac_state V).support (block_trans _) (block_sq _) (vacProject V) _

theorem vacuum_dot (V : Type) [Fintype V] :
    ((1/2 : ℝ)^Fintype.card V) * (vacuum V ⬝ᵥ vacuum V) = 1 := by
  have he := vacuum_fix V
  rw [vacuum_col] at he
  exact (smul_left_injective ℝ (vacuum_ne V)) (he.trans (one_smul ℝ _).symm)

theorem vac_compress (A : Op V) :
    block 0 * A * block 0 = vacEval V A • block 0 := by
  let p := ((1/2:ℝ)^Fintype.card V)
  have he : p * (vacuum V ⬝ᵥ A *ᵥ vacuum V) = vacEval V A := by
    rw [vac_expect, eq_div_iff (self_pos (vacuum_ne V)).ne', mul_right_comm, vacuum_dot,
      one_mul]
  rw [block_vacuum, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, rank_sandwich]
  simp only [smul_smul]
  change (p * (p * _)) • _ = (_ * p) • _
  rw [he, mul_comm]

def vacNorm (A : Op V) : ℝ := Real.sqrt (vacEval V (Aᵀ * A))

theorem vnorm_nn (A : Op V) : 0 ≤ vacNorm A := Real.sqrt_nonneg _

theorem vnorm_sq (A : Op V) : vacNorm A ^ 2 = vacEval V (Aᵀ * A) :=
  Real.sq_sqrt ((vac_state V).2.2 A)

theorem vnorm_eq {A B : Op V} (h : A * block 0 = B * block 0) :
    vacNorm A = vacNorm B := by
  have ht : block 0 * Aᵀ = block 0 * Bᵀ := by simpa using congrArg Matrix.transpose h
  unfold vacNorm
  rw [← eval_left (Aᵀ * A), ← mul_assoc, ht, mul_assoc, eval_left,
    ← eval_right (Bᵀ * A), mul_assoc, h, ← mul_assoc, eval_right]

@[simp] theorem vnorm_zero : vacNorm (0 : Op V) = 0 := by simp [vacNorm]
@[simp] theorem vnorm_one : vacNorm (1 : Op V) = 1 := by simp [vacNorm, (vac_state V).1]

theorem vnorm_smul (a : ℝ) (A : Op V) : vacNorm (a • A) = |a| * vacNorm A := by
  rw [vacNorm, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, map_smul,
    smul_eq_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rfl

theorem vnorm_add (A B : Op V) : vacNorm (A+B) ≤ vacNorm A + vacNorm B := by
  have hc : vacEval V (Aᵀ * B) ≤ vacNorm A * vacNorm B := by
    apply le_of_sq_le_sq _ (mul_nonneg (vnorm_nn _) (vnorm_nn _))
    rw [mul_pow, vnorm_sq, vnorm_sq]
    exact (vac_state V).cs A B
  have hs : vacEval V (Bᵀ * A) = vacEval V (Aᵀ * B) := by
    simpa using (vac_state V).2.1 (Aᵀ * B)
  apply le_of_sq_le_sq _ (add_nonneg (vnorm_nn _) (vnorm_nn _))
  rw [add_sq, vnorm_sq, vnorm_sq, vnorm_sq]
  simp only [transpose_add, mul_add, add_mul, map_add, hs]
  linarith

@[simp] theorem vnorm_neg (A : Op V) : vacNorm (-A) = vacNorm A := by
  simp [vacNorm]

theorem vnorm_sub (A B : Op V) : vacNorm (A-B) ≤ vacNorm A + vacNorm B := by
  rw [sub_eq_add_neg]
  exact (vnorm_add _ _).trans_eq (by rw [vnorm_neg])

theorem vnorm_sum {D : Type} (s : Finset D) (A : D → Op V) :
    vacNorm (∑ i ∈ s, A i) ≤ ∑ i ∈ s, vacNorm (A i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (vnorm_add _ _).trans (by gcongr)

end Kondo
