module

public import Kondo.Omit

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


theorem gauge_sub (v : d.Valid) (A B : Op V) :
    gaugeSum d.w (A-B) ≤ gaugeSum d.w A + gaugeSum d.w B := by
  rw [sub_eq_add_neg]
  apply (gauge_add v.nonneg _ _).trans
  exact le_of_eq (by simp [gaugeSum])

theorem gauge_res (v : d.Valid) (ho : Function.Injective o)
    (hx : block I * X = X) (he : create o A * X = create o B * X)
    (ha : gaugeSum d.w (A * X) ≤ a*(d.w I*vacNorm X)) (hb : gaugeSum d.w B ≤ b)
    (hc : a+b ≤ c) :
    gaugeSum d.w (residual o A * X) ≤ c*(d.w I*vacNorm X) := by
  rw [residual,sub_mul,he]
  apply (gauge_sub v _ _).trans
  have hh := control_create ho (v.factor V) B X
  rw [gauge_col _ hx] at hh
  have hn := mul_nonneg (v.nonneg I) (vnorm_nn X)
  apply (add_le_add ha (hh.trans (mul_le_mul_of_nonneg_right hb hn))).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hc hn

variable {K : V → V → ℝ}

set_option maxHeartbeats 450000 in
theorem Window.only (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : ∀ k, η k ≠ 0) (hx : block I * X = X)
    (hi : I i ≠ 0) (hb : 0 ≤ b)
    (hp : Paid d o i j (Kondo.post C i j) I X a)
    (ht : ∀ J : Pattern V, ∀ Y : Op V, block J * Y = Y → J j ≠ 0 →
      J i = I i → Independent o j i J Y →
      Paid d o j i (Kondo.post C i j) J Y (units (J j)*b))
    (hcost : a+s*b+d.skipOne s ≤ c) :
    gaugeSum d.w (residual o (dressed C (bond o i j)) * X) ≤ c*(d.w I*vacNorm X) := by
  have v := hw.band
  refine gauge_res v.toValid ho hx (create_blocked ho hx hi _) ?_
    (hw.skip_left ho hc (he i)) hcost
  have hh := collect_mixed v.toValid ho hc (he j) hw.ne.symm hx hi hb ht
  rw [bond_symm] at hh
  rw [hc.1.edge_dress ho,mul_assoc _ (pre C i j),hc.1.pre_live ho j hx hi,
    mul_assoc,mul_add,mul_add,add_mul]
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add hp
  rw [mul_comm s]
  exact hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.right hb)
    (mul_nonneg (v.nonneg _) (vnorm_nn _)))

theorem Window.occupied (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : ∀ k, η k ≠ 0) (hx : block I * X = X)
    (hi : I i ≠ 0) (hj : I j ≠ 0)
    (hp : Paid d o i j (Kondo.post C i j) I X a)
    (hcost : a+d.skipTwo s ≤ c) :
    gaugeSum d.w (residual o (dressed C (bond o i j)) * X) ≤ c*(d.w I*vacNorm X) := by
  have hh (A : Op V) : create o A * X = create o (P i * P j * A) * X := by
    rw [mul_assoc,← create_blocked ho hx hi,← create_blocked ho hx hj]
  refine gauge_res hw.band.toValid ho hx (hh _) ?_ (hw.skip_both ho hc (he i)) hcost
  rw [hc.1.edge_dress ho,mul_assoc _ (pre C i j),hc.1.pre_live ho j hx hi,
    hc.1.no_one i hx hj,add_zero,mul_assoc]
  exact hp

def EdgeCost (d : Tariff) (o : V → ℕ) (C : Table V) (i j : V) (I : Pattern V)
    (X : Op V) :=
  gaugeSum d.w (residual o (dressed C (bond o i j)) * X) ≤
    (59/20)*(fee (I i) + fee (I j))*(d.w I*vacNorm X)

theorem EdgeCost.swap (h : EdgeCost d o C i j I X) : EdgeCost d o C j i I X := by
  rw [EdgeCost,bond_symm,add_comm]
  exact h

theorem Window.first_live (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : ∀ k, η k ≠ 0) (hx : block I * X = X)
    (hi : I i ≠ 0) (hj : I j = 0) : EdgeCost d o C i j I X := by
  have v := hw.band
  have hf := hw.usual ho hc.1
  rcases tag_live hi with h|h
  · apply hw.only ho hc he hx hi (show (0:ℝ) ≤ 12/5 by norm_num)
      (hf.T0 v.toValid ho hw.ne hx h hj)
    · intro J Y hy hJ ht hn
      exact hf.usual_rev.extraT v ho hw.ne.symm hy hJ (ht.trans h) hn
    · simpa [fee,h,hj] using v.single_T
  · apply hw.only ho hc he hx hi v.indie_nn (hf.Q0 v ho hw.ne hx h hj)
    · intro J Y hy hJ ht hn
      exact hf.usual_rev.extraQ v ho hw.ne.symm hy hJ (ht.trans h) hn
    · simpa [fee,h,hj] using v.single_Q

theorem Window.both_live (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : ∀ k, η k ≠ 0) (hx : block I * X = X)
    (hi : I i ≠ 0) (hj : I j ≠ 0) : EdgeCost d o C i j I X := by
  have v := hw.band
  have hf := hw.usual ho hc.1
  rcases tag_live hi with h|h <;> rcases tag_live hj with t|t
  · apply hw.occupied ho hc he hx hi hj (hf.TT v.toValid ho hw.ne hx h t)
    simpa [fee,h,t,one_add_one_eq_two] using v.both_T
  · apply hw.occupied ho hc he hx hi hj (hf.usual_rev.QT v ho hw.ne.symm hx t h).flip
    simpa [fee,h,t] using v.both_mix
  · apply hw.occupied ho hc he hx hi hj (hf.QT v ho hw.ne hx h t)
    simpa [fee,h,t,add_comm] using v.both_mix
  · apply hw.occupied ho hc he hx hi hj (hf.QQ_price v ho hw.ne hx h t)
    simpa [fee,h,t] using v.both_Q

theorem Window.column (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : ∀ k, η k ≠ 0) (hx : block I * X = X) :
    EdgeCost d o C i j I X := by
  by_cases hi : I i = 0
  · by_cases hj : I j = 0
    · have hz : ∀ k ∈ ({i,j} : Finset V), I k = 0 := by
        intro k hk
        simp at hk
        rcases hk with rfl|rfl <;> assumption
      simp [EdgeCost,residual_miss ho hc.1 (inside_bond ho i j).exterior
        (gamma_bond _ _ _) hz hx,hi,hj,fee]
    · exact (hw.swap.first_live ho hc he hx hj hi).swap
  by_cases hj : I j = 0
  · exact hw.first_live ho hc he hx hi hj
  exact hw.both_live ho hc he hx hi hj

end Kondo
