module

public import Kondo.Spectrum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Kondo

namespace Fold

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}

omit [Fintype I] [DecidableEq I] in
theorem real_pos_trans (ha : A.PosSemidef) : Aᵀ = A :=
  isHermitian_iff_isSymm.mp ha.isHermitian

theorem decompose_real (ha : Aᵀ = A) :
    ∃ P N : Matrix I I ℝ, P.PosSemidef ∧ N.PosSemidef ∧ P * N = 0 ∧ P - N = A := by
  have hs : IsSelfAdjoint A := isHermitian_iff_isSymm.mpr ha
  exact ⟨A⁺,A⁻,nonneg_iff_posSemidef.mp (CFC.posPart_nonneg A),
    nonneg_iff_posSemidef.mp (CFC.negPart_nonneg A),
    CFC.posPart_mul_negPart A,CFC.posPart_sub_negPart A hs⟩

theorem pos_product (ha : A.PosSemidef) (hb : B.PosSemidef) : 0 ≤ trace (A*B) := by
  let P := CFC.sqrt B
  have he : P * P = B := CFC.sqrt_mul_sqrt_self B hb.nonneg
  have hp : P.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hx := (ha.mul_mul_conjTranspose_same P).trace_nonneg
  rw [conjTranspose_eq_transpose_of_trivial,real_pos_trans hp,mul_assoc,trace_mul_comm,
    mul_assoc,he] at hx
  exact hx

omit [DecidableEq I] in
theorem transport_pos {K : Type} (ha : A.PosSemidef) (R : Matrix K I ℝ) :
    (R * A * Rᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using ha.mul_mul_conjTranspose_same R

omit [DecidableEq I] in
theorem real_pos (ha : A.PosSemidef) (v : I → ℝ) : 0 ≤ v ⬝ᵥ A *ᵥ v := by
  simpa only [star_trivial] using ha.dotProduct_mulVec_nonneg v

omit [DecidableEq I] in
theorem real_null (ha : A.PosSemidef) {v : I → ℝ} :
    v ⬝ᵥ A *ᵥ v = 0 ↔ A *ᵥ v = 0 := by
  simpa only [star_trivial] using ha.dotProduct_mulVec_zero_iff (x := v)

theorem null_diag (ha : A.PosSemidef) {i : I} (h : A i i = 0) (j : I) : A j i = 0 := by
  have hx : A *ᵥ Pi.single i 1 = 0 := (real_null ha).mp (by simp [h])
  simpa using congrFun hx j

end Fold
end Kondo
