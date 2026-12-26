module

public import Kondo.ShearGood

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
theorem swap_trans {P Q : Matrix I I ℝ} (h : Commute P Q) : Commute Pᵀ Qᵀ := by
  simpa only [transpose_mul] using! congrArg Matrix.transpose h.symm.eq

omit [DecidableEq I] in
theorem same {U V M N : Matrix I I ℝ} (hm : Commute U V) (hn : Commute M N) :
    Commute (U ⊗ₖ M) (V ⊗ₖ N) := by
  unfold Commute SemiconjBy
  rw [← mul_kronecker_mul,← mul_kronecker_mul,hm.eq,hn.eq]

theorem tag_comm {U V : Matrix I I ℝ} (h : U*V= -(V*U)) (k : U*Vᵀ= -(Vᵀ*U)) (v : ℝ) :
    Commute U (tag V v) := by
  have hm : Commute U (Vᵀ*V) := by
    unfold Commute SemiconjBy
    rw [← mul_assoc,k,neg_mul,mul_assoc,h,mul_neg,neg_neg,mul_assoc]
  exact ((Commute.one_right _).sub_right hm).add_right (hm.smul_right _)

theorem tag_t (V : Matrix I I ℝ) (v : ℝ) : (tag V v)ᵀ = tag V v := by
  simp [tag]

omit [DecidableEq I] in
theorem stack {E F M N : Matrix I I ℝ} (he : Commute E F)
    (hk : Commute E Fᵀ) (hm : Commute Fᵀ M) (hn : Commute E N) :
    (E*F)ᵀ * (M*N) * (E*F) = (Eᵀ*M*E)*(Fᵀ*N*F) := by
  have h := ((swap_trans he).symm.mul_right hm).mul_right hk.symm
  calc
    _ = Fᵀ*((Eᵀ*M*E)*N)*F := by
      rw [transpose_mul]
      simp only [mul_assoc]
      rw [← mul_assoc N E,hn.symm.eq,mul_assoc]
    _ = _ := by rw [← mul_assoc Fᵀ,h.eq]; simp only [mul_assoc]

end Pulse

end Kondo
