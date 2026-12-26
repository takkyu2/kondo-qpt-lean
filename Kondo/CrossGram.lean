module

public import Kondo.PolarTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Kondo

namespace Mirror

open Kondo.Fold

variable {I : Type} [Fintype I] {X P Q : Matrix I I ℝ}

variable {W : Type} [Fintype W] {K : W → W → ℝ}

theorem psd_sum (hk : (Matrix.of K).PosSemidef) (f : W → W → ℝ)
    (hf : ∀ v : W → ℝ, 0 ≤ ∑ i, ∑ j, v i * v j * f i j) :
    0 ≤ ∑ i, ∑ j, K i j * f i j := by
  obtain ⟨R,hr,he⟩ := sqrt_pos hk
  have h (i j) : K i j = ∑ k, R i k * R j k := by
    change Matrix.of K i j = _
    rw [← he]
    have hv : R * Rᵀ = R * R := by rw [real_pos_trans hr]
    rw [← hv, Matrix.mul_apply]
    rfl
  simp_rw [h,Finset.sum_mul]
  simp_rw [show ∀ i, (∑ j, ∑ k, R i k * R j k * f i j) =
    ∑ k, ∑ j, R i k * R j k * f i j from fun i => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun _ _ => hf _

theorem collect (A B : W → Matrix I I ℝ) (X : Matrix I I ℝ) (v : W → ℝ) :
    pair X ((∑ i, v i • A i)*X*(∑ j, v j • B j)ᵀ) =
      ∑ i, ∑ j, v i*v j*pair X (A i*X*(B j)ᵀ) := by
  simp only [pair,transpose_sum,transpose_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,trace_sum,trace_smul,smul_eq_mul,mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Polar.schwarz (h : Polar X P Q) (hk : (Matrix.of K).PosSemidef)
    (A B : W → Matrix I I ℝ) :
    2*(∑ i, ∑ j, K i j*pair X (A i*X*(B j)ᵀ)) ≤
      (∑ i, ∑ j, K i j*pair P (A i*P*(A j)ᵀ)) +
      ∑ i, ∑ j, K i j*pair Q (B i*Q*(B j)ᵀ) := by
  have hu := psd_sum hk (fun i j =>
    pair P (A i*P*(A j)ᵀ) + pair Q (B i*Q*(B j)ᵀ) - 2*pair X (A i*X*(B j)ᵀ))
  have ht (v : W → ℝ) := h.cross (∑ i, v i • A i) (∑ j, v j • B j)
  simp only [collect,Finset.mul_sum] at ht
  have hv := hu (fun v => by
    simp only [mul_sub,mul_add,mul_left_comm _ (2:ℝ),sum_add_distrib,sum_sub_distrib]
    exact sub_nonneg.mpr (ht v))
  simp only [mul_sub,mul_add,mul_left_comm _ (2:ℝ),sum_add_distrib,sum_sub_distrib] at hv
  simp only [Finset.mul_sum]
  exact sub_nonneg.mp hv

end Mirror

end Kondo
