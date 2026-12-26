module

public import Kondo.Internal
public import Kondo.Control

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V}
  {S : Finset V} {C : Table V} {A B : Op V}

theorem Exterior.far (ho : Function.Injective o) (ha : Exterior o S A)
    (hb : Pure o I B) (hd : ∀ i ∈ S, I i = 0) : Commute B A := by
  change B * A = A * B
  rw [← hb.rebuild ho, piece, create, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases he : tags x = I
  · have hw : word o x * A = A * word o x := by
      apply wordList_comm
      intro i _
      by_cases hi : i ∈ S
      · have ht : x i = 0 := (label_z _).mp (show tags x i = 0 by rw [he,hd i hi])
        simp [ht]
      exact ha i hi _
    rw [smul_mul_assoc,mul_smul_comm,hw]
  · have hz : block I * (word o x * block 0) = 0 := by rw [tagged_hit o ho]; simp [he]
    have ht := congrArg Matrix.transpose hz
    simp only [transpose_mul,block_trans,transpose_zero] at ht
    rw [← eval_left ((word o x)ᵀ * _), ← mul_assoc, ← mul_assoc, ht, zero_mul, map_zero,
        zero_smul,zero_mul,mul_zero]

theorem Exterior.far_sum (ho : Function.Injective o) (ha : Exterior o S A)
    (h : Cluster o C) (s : Finset (Pattern V)) (hd : ∀ I ∈ s, ∀ i ∈ S, I i = 0) :
    Commute (∑ I ∈ s, C I) A := by
  change _ * _ = _ * _
  rw [Finset.sum_mul,Finset.mul_sum]
  exact sum_congr rfl fun I hi => (ha.far ho (h.pure I) (hd I hi)).eq

theorem Exterior.transformed (ha : Exterior o S A) (h : Cluster o C) :
    Exterior o S (dressed C A) := by
  intro i hi a
  have hc : Commute (totalC C) (maker o i a) :=
    (h.sum_out univ i (notMem_empty _) a).symm
  exact (dress_algebra _ hc (ha i hi a)).eq

theorem Exterior.residual (ho : Function.Injective o) (ha : Exterior o S A)
    (he : Commute (gamma V) A) : Exterior o S (Kondo.residual o A) := by
  intro i hi a
  rw [Kondo.residual,mul_sub,sub_mul,ha i hi a,create_even ho he i (notMem_empty _) a]

theorem residual_miss (ho : Function.Injective o) (h : Cluster o C)
    (ha : Exterior o S A) (he : Commute (gamma V) A)
    (hd : ∀ i ∈ S, I i = 0) (hb : block I * B = B) :
    residual o (dressed C A) * B = 0 := by
  have ht := (ha.transformed h).residual ho (dress_even h he)
  have hz := separates o ht (residual_vac o _)
  rw [← hb,← emptyAt_push S I hd,← mul_assoc,← mul_assoc,hz,zero_mul,zero_mul]

end Kondo
