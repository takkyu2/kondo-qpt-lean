module

public import Kondo.PSDR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Kondo

namespace Mirror

open Kondo.Fold

variable {I : Type} [Fintype I] {X P Q : Matrix I I ℝ}

theorem two_blocks (hp : P.PosSemidef) (hq : Q.PosSemidef) :
    (fromBlocks P 0 0 Q).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [IsHermitian,fromBlocks_conjTranspose,hp.isHermitian.eq,hq.isHermitian.eq,
      conjTranspose_zero]
  intro x
  simpa [fromBlocks_mulVec,dotProduct,Fintype.sum_sum_type] using
    add_nonneg (real_pos hp (x ∘ Sum.inl)) (real_pos hq (x ∘ Sum.inr))

theorem abs_pm {A D : Matrix I I ℝ} (h : Aᵀ = A) (hd : D.PosSemidef)
    (he : D * D = A * A) : (D+A).PosSemidef ∧ (D-A).PosSemidef := by
  obtain ⟨P,N,hp,hn,hz,hm⟩ := decompose_real h
  have hr : N*P = 0 := by
    rw [← real_pos_trans hp,← real_pos_trans hn,← transpose_mul,hz,transpose_zero]
  have hx : (P+N) * (P+N) = A*A := by
    rw [← hm,add_mul,mul_add,mul_add,sub_mul,mul_sub,mul_sub,hz,hr]
    abel
  have ht := (CFC.sqrt_unique he hd.nonneg).symm.trans
    (CFC.sqrt_unique hx (hp.add hn).nonneg)
  rw [ht,← hm,show P+N+(P-N) = P+P by abel,show P+N-(P-N) = N+N by abel]
  exact ⟨hp.add hp,hn.add hn⟩

theorem sqrt_pos {A : Matrix I I ℝ} (hp : A.PosSemidef) :
    ∃ R : Matrix I I ℝ, R.PosSemidef ∧ R*R = A :=
  ⟨CFC.sqrt A,nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _),
    CFC.sqrt_mul_sqrt_self A hp.nonneg⟩

structure Polar (X P Q : Matrix I I ℝ) : Prop where
  left : P.PosSemidef
  right : Q.PosSemidef
  ll : P*P = X*Xᵀ
  rr : Q*Q = Xᵀ*X

theorem polar_exists (X : Matrix I I ℝ) : ∃ P Q, Polar X P Q := by
  obtain ⟨P,hp,he⟩ := sqrt_pos (posSemidef_self_mul_conjTranspose X)
  obtain ⟨Q,hq,hf⟩ := sqrt_pos (posSemidef_conjTranspose_mul_self X)
  simp only [conjTranspose_eq_transpose_of_trivial] at he hf
  exact ⟨P,Q,hp,hq,he,hf⟩

theorem Polar.blocks (h : Polar X P Q) :
    (fromBlocks P X Xᵀ Q).PosSemidef ∧ (fromBlocks P (-X) (-Xᵀ) Q).PosSemidef := by
  let A := fromBlocks (0 : Matrix I I ℝ) X Xᵀ 0
  have ha : Aᵀ = A := by simp [A,fromBlocks_transpose]
  have hd := two_blocks h.left h.right
  have he : fromBlocks P 0 0 Q * fromBlocks P 0 0 Q = A*A := by
    simp [A,fromBlocks_multiply,h.ll,h.rr]
  simpa only [A,sub_eq_add_neg,fromBlocks_neg,fromBlocks_add,add_zero,zero_add,neg_zero]
    using abs_pm ha hd he

end Mirror

end Kondo
