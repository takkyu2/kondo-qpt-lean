module

public import Kondo.Quanta

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

theorem singlet_apply (a b : Orb) : singlet a b = (1/2 : ℝ) * (localVac a * localVac b) := by
  fin_cases a <;> fin_cases b <;>
    norm_num [singlet, localVac, E, Matrix.single_apply]

theorem block_vacuum (V : Type) [Fintype V] :
    block (0 : Pattern V) = ((1/2 : ℝ)^Fintype.card V) • vecMulVec (vacuum V) (vacuum V) := by
  ext x y
  rw [block, tensorOp_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
  change (∏ i : V, singlet (x i) (y i)) = _
  simp only [singlet_apply, prod_mul_distrib, Finset.prod_const, card_univ, vacuum]

theorem vacuum_col (v : Config V → ℝ) :
    block (0 : Pattern V) *ᵥ v =
      (((1/2 : ℝ)^Fintype.card V) * (vacuum V ⬝ᵥ v)) • vacuum V := by
  rw [block_vacuum, smul_mulVec, vecMulVec_mulVec]
  ext x
  simp
  ring

theorem vacuum_fix (V : Type) [Fintype V] :
    block (0 : Pattern V) *ᵥ vacuum V = vacuum V := by
  have h0 : ∑ I : Pattern V, block I *ᵥ vacuum V = vacuum V := by
    rw [← Matrix.sum_mulVec, block_sum, one_mulVec]
  rw [Finset.sum_eq_single (0 : Pattern V)] at h0
  · exact h0
  · intro I _ hi
    obtain ⟨i, hh⟩ := Function.ne_iff.mp hi
    change I i ≠ 0 at hh
    rw [← vac_P i, mulVec_mulVec, ← partAt_zero, block_partAt]
    simp [hh]
  · simp

theorem vacuum_orth {v : Config V → ℝ} :
    block (0 : Pattern V) *ᵥ v = 0 ↔ vacuum V ⬝ᵥ v = 0 := by
  rw [vacuum_col, smul_eq_zero]
  simp [vacuum_ne, mul_eq_zero]

theorem vacuum_total (V : Type) [Fintype V] : totalQ V *ᵥ vacuum V = 0 := by
  simp [totalQ, Matrix.sum_mulVec, vac_C]

end Kondo
