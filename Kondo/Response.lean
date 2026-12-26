module

public import Kondo.Mass

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {C : Table V} {X Y : Op V} {b : ℝ}

theorem gauge_eq (w : Pattern V → ℝ) (h : X * block 0 = Y * block 0) :
    gaugeSum w X = gaugeSum w Y := by
  exact sum_congr rfl fun I _ => congrArg (w I * ·) (vnorm_eq (by rw [mul_assoc,h,mul_assoc]))

theorem creation_comm (o : V → ℕ) (X : Op V) (h : Exterior o ∅ Y) :
    comm X Y * block 0 = residual o X * Y * block 0 := by
  rw [comm,residual,sub_mul,sub_mul,sub_mul,h.create_comm,mul_assoc Y (create o X),create_column,mul_assoc Y]

theorem gauge_comm (o : V → ℕ) (w : Pattern V → ℝ) (X : Op V) (h : Exterior o ∅ Y) :
    gaugeSum w (comm X Y) = gaugeSum w (residual o X * Y) :=
  gauge_eq w (creation_comm o X h)

theorem partial_block (h : Cluster o C) (s : Finset (Pattern V)) (I : Pattern V) :
    block I * (∑ J ∈ s, C J) * block 0 =
      if I ∈ s then C I * block 0 else 0 := by
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  have he (J : Pattern V) : block I * (C J * block 0) =
      if J = I then C J * block 0 else 0 := by
    split
    · subst J; exact (h.pure I).on_vac
    next hj =>
      rw [← (h.pure J).on_vac,← mul_assoc,block_orth (Ne.symm hj),zero_mul]
  simp only [he,sum_ite_eq']

theorem partial_gauge (h : Cluster o C) (w : Pattern V → ℝ) (s : Finset (Pattern V)) :
    gaugeSum w (∑ J ∈ s, C J) = ∑ I ∈ s, w I * vacNorm (C I) := by
  have he (I : Pattern V) : vacNorm (block I * ∑ J ∈ s, C J) =
      if I ∈ s then vacNorm (C I) else 0 := by
    rw [← vnorm_vac,partial_block h]
    split <;> simp [vnorm_vac,vnorm_zero]
  simp only [gaugeSum,he,mul_ite,mul_zero,← Finset.sum_filter, filter_mem_eq_inter,
    univ_inter]

theorem total_gauge (h : Cluster o C) (w : Pattern V → ℝ) :
    gaugeSum w (totalC C) = ∑ I, w I * vacNorm (C I) := partial_gauge h _ _

theorem ColumnBound.on_cluster (hw : Factor w) (h : Cluster o C) (hc : ColumnBound w b X)
    (s : Finset (Pattern V)) :
    gaugeSum w (X * (∑ I ∈ s, C I)) ≤ b * ∑ I ∈ s, cost I * w I * vacNorm (C I) := by
  apply (hc.total hw.nn _).trans
  have he := partial_gauge h (fun I => b * cost I * w I) s
  unfold gaugeSum at he
  rw [he,Finset.mul_sum]
  exact sum_le_sum fun _ _ => by simp only [mul_assoc]; exact le_rfl

theorem dress_product (A X Y : Op V) : dress A (X*Y) = dress A X * dress A Y := by
  simp only [dress,mul_assoc]
  rw [← mul_assoc (NormedSpace.exp A),exp_cancel',one_mul]

theorem dress_sub (A X Y : Op V) : dress A (X-Y) = dress A X - dress A Y := by
  simp [dress,mul_sub,sub_mul]

theorem dress_commutator (A X Y : Op V) :
    dress A (comm X Y) = comm (dress A X) (dress A Y) := by
  rw [comm,dress_sub,dress_product,dress_product,comm]

theorem root_identity (ho : Function.Injective o) (h : Cluster o C) (X : Op V) (i : V) :
    comm (dressed C X) (P i) =
      dressed C (comm X (P i)) + comm (dressed C X) (rooted C i) := by
  have he : dressed C (comm X (P i)) = comm (dressed C X) (dressed C (P i)) :=
    dress_commutator _ _ _
  rw [he,dress_P ho h]
  simp only [comm, mul_sub, sub_mul]
  abel

end Kondo
