module

public import Kondo.PulseFlow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

omit [DecidableEq I] in
theorem twin_comm {U J K : Matrix I I ℝ}
    (h : U * J = -(J * U)) (k : U * K = -(K * U)) :
    Commute (U ⊗ₖ U) (J ⊗ₖ K) := by
  unfold Commute SemiconjBy
  rw [← mul_kronecker_mul,← mul_kronecker_mul,h,k]
  ext
  simp

theorem twin_drift {U L M J : Matrix I I ℝ} (h : U*L-L*U = J) (k : U*M-M*U = J) :
    (U ⊗ₖ U) * drift L M - drift L M * (U ⊗ₖ U) = J ⊗ₖ U + U ⊗ₖ J := by
  simp only [drift,mul_add,add_mul,← mul_kronecker_mul,one_mul,mul_one]
  rw [sub_eq_iff_eq_add.mp h,sub_eq_iff_eq_add.mp k,add_kronecker,kronecker_add]
  abel

omit [Fintype I] [DecidableEq I] in
theorem complete (x : ℝ) (U J : Matrix I I ℝ) :
    J ⊗ₖ J - x • (J ⊗ₖ U + U ⊗ₖ J) + x^2 • (U ⊗ₖ U) =
    (J - x • U) ⊗ₖ (J - x • U) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,kronecker_apply,smul_eq_mul]
  ring

end Pulse

end Kondo
