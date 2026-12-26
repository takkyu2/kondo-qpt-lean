module

public import Kondo.Reflected

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

theorem real_sub {A : Matrix W W ℝ} (h : (A.map Complex.ofReal).PosSemidef) :
    A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    have hv := congrArg (fun B : Matrix W W ℂ => B i j) h.isHermitian.eq
    simpa using hv
  intro x
  have hv := h.dotProduct_mulVec_nonneg (fun i => (x i : ℂ))
  have he : star (fun i => (x i : ℂ)) ⬝ᵥ A.map Complex.ofReal *ᵥ (fun i => (x i : ℂ)) =
      ((star x ⬝ᵥ A *ᵥ x : ℝ) : ℂ) := by
    simp [mulVec,dotProduct]
  rw [he] at hv
  simpa using hv

theorem schur_square {B : Matrix W W ℂ} (h : B.PosSemidef) :
    (Matrix.of fun i j => ‖B i j‖^2).PosSemidef := by
  apply real_sub
  have he (i j : W) : B j i = conj (B i j) := by
    simpa using congrArg (fun A : Matrix W W ℂ => A j i) h.isHermitian.eq.symm
  convert h.hadamard h.transpose using 1
  ext i j
  simp only [Matrix.map_apply,of_apply,hadamard_apply,transpose_apply,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,he i j]

end Mirror

end Kondo
