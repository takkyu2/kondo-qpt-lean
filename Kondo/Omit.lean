module

public import Kondo.Collect

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


theorem create_blocked (ho : Function.Injective o) (hx : block I * X = X)
    (hi : I i ≠ 0) (A : Op V) : create o A * X = create o (P i * A) * X := by
  rw [← sum_piece,← sum_piece,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro J _
  have he : block J * P i = if J i = 0 then block J else 0 := block_partAt J i 0
  by_cases hj : J i = 0
  · rw [piece,piece,← mul_assoc (block J) (P i),he,ite_eq_left hj]
  have hz : piece o J A * X = 0 := by
    conv_lhs => rw [← hx]
    rw [← mul_assoc,(piece_pure o ho J A).miss hj hi,zero_mul]
  rw [hz,piece,← mul_assoc (block J) (P i),he,ite_eq_right hj,zero_mul,create_zero,zero_mul]

theorem blank_price (v : d.Valid) (ho : Function.Injective o)
    (h : i ≠ j) {f : Bill} (hc : Cover d i j F f) (hf : f.neither = 0) :
    gaugeSum d.w (F * bond o i j) = 0 := by
  apply le_antisymm _ (gauge_nn v.nonneg _)
  have he := hc.noQQ v ho h (block_sq 0) (by simp) (by simp) hf
  rw [Paid,← mul_assoc,gauge_right_vac,zero_mul] at he
  exact he

theorem pre_bound (v : d.Valid) (o : V → ℕ) (i j : V) (C : Table V)
    (ha : gaugeSum d.w (F * bond o i j) = 0)
    (hl : gaugeSum d.w (F * (bond o i j * oneEnd C i j)) ≤ a)
    (hr : gaugeSum d.w (F * (bond o i j * oneEnd C j i)) ≤ b)
    (ht : gaugeSum d.w (F * (bond o i j * twoEnds C i j)) ≤ c)
    (hs : gaugeSum d.w (F * (bond o i j * (oneEnd C i j * oneEnd C j i))) ≤ t) :
    gaugeSum d.w (F * (bond o i j * pre C i j)) ≤ a+b+c+t := by
  simp only [pre,mul_add,mul_one]
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add _ hs
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add _ ht
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add _ hr
  apply (gauge_add v.nonneg _ _).trans
  rw [ha,zero_add]
  exact hl

variable {K : V → V → ℝ}

set_option maxHeartbeats 450000 in
theorem Window.skip_left (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : η i ≠ 0) :
    gaugeSum d.w (P i * dressed C (bond o i j)) ≤ d.skipOne s := by
  have h := hw.ne
  have v := hw.band
  have hf := hw.once ho hc.1
  have vl := v.toValid
  have hl := collect_one vl hc.1
    (fun _ _ ha hi hj => hf.front_skip vl ho h ha hi hj)
  have hr := collect_one (i := j) (j := i) (F := P i * Kondo.post C i j)
    (a := 0) vl hc.1 (fun _ _ ha _ hj => by
      rw [mul_zero]; exact (hf.right_skip vl ho h ha hj).flip)
  rw [bond_symm,zero_mul] at hr
  have ht := collect_joint vl hc.1
    (fun _ _ ha hi hj => hf.both_skip v ho h ha hi hj)
  have hs := collect_both vl ho hc he h zero_le_one
    (fun _ _ ha hi hj ff => hf.separate_skip v ho h ha hi hj ff)
  rw [hc.1.edge_dress ho,mul_assoc (Kondo.post C i j),← mul_assoc (P i)]
  apply (pre_bound vl o i j C (blank_price vl ho h hf rfl) hl hr ht hs).trans
  have hm := mul_le_mul hw.left hw.right (single_nn (vl.factor _) C _ _) v.nn
  unfold Tariff.skipOne
  linarith only [hw.left,hw.both,hm]

set_option maxHeartbeats 450000 in
theorem Window.skip_both (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : η i ≠ 0) :
    gaugeSum d.w (P i * P j * dressed C (bond o i j)) ≤ d.skipTwo s := by
  have h := hw.ne
  have v := hw.band.toValid
  have hf := hw.twice hc.1
  have hl := collect_one (i := i) (j := j) (F := P i * P j * Kondo.post C i j)
    (a := 0) v hc.1 (fun _ _ ha _ hj => by
      rw [mul_zero]
      exact (hf.twice_rev.noTwo v ho h.symm ha (by simp [hj])).flip)
  have hr := collect_one (i := j) (j := i) (F := P i * P j * Kondo.post C i j)
    (a := 0) v hc.1 (fun _ _ ha _ hj => by
      rw [mul_zero]
      exact (hf.noTwo v ho h ha (by simp [hj])).flip)
  rw [bond_symm,zero_mul] at hr
  rw [zero_mul] at hl
  have ht := collect_joint v hc.1
    (fun _ _ ha hi hj => hf.two_paid v ho h ha hi hj)
  have hn : 0 ≤ 1/(4*d.y) := by have := v.hy; positivity
  have hs := collect_both v ho hc he h hn
    (fun _ _ ha hi hj ff => hf.two_separate v ho h ha hi hj ff)
  rw [hc.1.edge_dress ho,mul_assoc (Kondo.post C i j),← mul_assoc (P i * P j)]
  apply (pre_bound v o i j C (blank_price v ho h hf rfl) hl hr ht hs).trans
  have hm := mul_le_mul hw.left hw.right (single_nn (v.factor _) C _ _) hw.band.nn
  unfold Tariff.skipTwo
  have := v.hy
  field_simp
  linarith only [hw.both,hm]

end Kondo
