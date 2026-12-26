module

public import Kondo.Norm

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {X Y D R : Op V} {I : Pattern V} {d u b a t g : ℝ}

def Barrier (D : Op V) (d u a : ℝ) : Prop :=
  (∀ I, D * block I = block I * D) ∧
  ∀ I : Pattern V, I ≠ 0 → ∀ X : Op V, block I * X = X →
    a * vacNorm X ^ 2 ≤ level I d u * vacNorm X ^ 2 + vacEval V (Xᵀ * (D * X))

theorem vnorm_charge (h : block I * X = X) :
    vacNorm (totalQ V * X) ≤ (qCount I:ℝ) * vacNorm X := by
  have he (i : ↥(modes I 2)) : vacNorm (atSite i.val charge * X) = vacNorm X := by
    have hi := (mem_modes _ _ _).mp i.property
    have hq : Q i.val * X = X := by
      conv_lhs => rhs; rw [← h]
      rw [← mul_assoc]
      simp [hi,h]
    unfold vacNorm
    rw [transpose_mul, lift_transpose, charge_trans, mul_assoc, ← mul_assoc (atSite _ _),
      ← lift_mul, ← Q, hq]
  have hr : totalQ V * X = ∑ i : ↥(modes I 2), atSite i.val charge * X := by
    conv_lhs => rhs; rw [← h]
    rw [← mul_assoc,totalQ_modes,Finset.sum_mul]
    simp_rw [mul_assoc,h]
    exact (Finset.sum_attach (modes I 2) (fun i => atSite i charge * X)).symm
  rw [hr]
  apply (vnorm_sum _ _).trans
  simp only [he, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, qCount, le_refl]

theorem barrier_zero (V : Type) [Fintype V] (hd : 0 ≤ d) (hu : 0 ≤ u) :
    Barrier (0:Op V) d u (3*d/4) := by
  refine ⟨by simp, ?_⟩
  intro I hi X _
  simp only [zero_mul, mul_zero, map_zero, add_zero]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold level
  linarith [mul_le_mul_of_nonneg_left (cost_pos hi) hd,
    mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (qCount I))]

theorem barrier_neutral (V : Type) [Fintype V] (hd : 0 ≤ d) (hu : 0 ≤ u) :
    Barrier ((d/4) • (totalQ V * totalQ V)) d u d := by
  constructor
  · intro I
    rw [smul_mul_assoc, mul_smul_comm, mul_assoc, totalQ_block, ← mul_assoc,
      totalQ_block, mul_assoc]
  intro I hi X hx
  rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  have huq := mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (qCount I))
  by_cases hq : qCount I = 1
  · have he : totalQ V * totalQ V * X = X := by
      conv_lhs => rhs; rw [← hx]
      rw [← mul_assoc, totalQ_single hq, hx]
    rw [he, ← vnorm_sq, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold level
    linarith [mul_le_mul_of_nonneg_left (cost_pos hi) hd]
  have hq2 : 0 ≤ vacEval V (Xᵀ * (totalQ V * totalQ V * X)) := by
    have he := (vac_state V).2.2 (totalQ V * X)
    simpa only [transpose_mul,totalQ_trans,mul_assoc] using he
  apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hq2)
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  unfold level
  linarith [mul_le_mul_of_nonneg_left (cost_neutral hi hq) hd]

theorem barrier_linear (V : Type) [Fintype V] (hd : 0 ≤ d)
    {l : ℝ} (hl : |l| ≤ 3*d/4 + u/2) :
    Barrier (l • totalQ V) d u 0 := by
  refine ⟨?_, ?_⟩
  · intro I
    rw [smul_mul_assoc, mul_smul_comm, totalQ_block]
  intro I _ X hx
  rw [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, zero_mul]
  have he : |l * vacEval V (Xᵀ * (totalQ V * X))| ≤ level I d u * vacNorm X ^ 2 := by
    rw [abs_mul]
    have hh := (vnorm_cs X (totalQ V * X)).trans
      (mul_le_mul_of_nonneg_left (vnorm_charge hx) (vnorm_nn _))
    apply (mul_le_mul hl hh (abs_nonneg _) ((abs_nonneg _).trans hl)).trans
    unfold level cost
    linarith [mul_nonneg (mul_nonneg hd (Nat.cast_nonneg (α := ℝ) (tCount I))) (sq_nonneg (vacNorm X))]
  linarith [(abs_le.mp he).1]

end Kondo
