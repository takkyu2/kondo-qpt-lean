module

public import Kondo.Window

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


theorem Window.post_one (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) (ha : block I * A = A) (hi : I i ≠ 0) :
    gaugeSum d.w (Kondo.post C i j * A) ≤ (1+s)*d.w I*vacNorm A := by
  rw [hc.post_live ho j ha hi]
  have he := ((Control.one _).sub (hw.band.factor _) (hw.swap.one ho hc)) A
  rw [gauge_col _ ha,← mul_assoc] at he
  exact he

theorem Window.usual (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Cover d i j (Kondo.post C i j) (usual d s) := by
  intro I A ha
  by_cases hi : I i = 0
  · by_cases hj : I j = 0
    · have he := hw.post ho hc A
      rw [gauge_col _ ha,← mul_assoc] at he
      simpa [Kondo.usual,Bill.fee,hi,hj] using he
    rw [hc.post_symm ho i j]
    simpa [Kondo.usual,Bill.fee,hi,hj] using hw.swap.post_one ho hc ha hj
  by_cases hj : I j = 0
  · simpa [Kondo.usual,Bill.fee,hi,hj] using hw.post_one ho hc ha hi
  rw [hc.post_live ho j ha hi,sub_mul,one_mul,hc.no_one i ha hj,sub_zero,gauge_col _ ha]
  simp [Kondo.usual,Bill.fee,hi,hj]

theorem Cluster.post_hide (hc : Cluster o C) (i j : V) :
    P i * post C i j = (1-oneEnd C j i) * P i := by
  rw [post,mul_add,mul_sub,mul_sub,mul_sub,mul_one,hc.one_dst,hc.one_off,hc.two_dst,
    ← mul_assoc,hc.one_dst,zero_mul,add_zero,sub_zero,sub_zero,sub_mul,one_mul]

theorem Window.once (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Cover d i j (P i * Kondo.post C i j) (once s) := by
  intro I A ha
  rw [hc.post_hide,mul_assoc]
  by_cases hi : I i = 0
  · rw [kept_P ha hi]
    by_cases hj : I j = 0
    · have he := ((Control.one _).sub (hw.band.factor _) (hw.swap.one ho hc)) A
      rw [gauge_col _ ha,← mul_assoc] at he
      simpa [Kondo.once,Bill.fee,hi,hj] using he
    rw [sub_mul,one_mul,hc.no_one i ha hj,sub_zero,gauge_col _ ha]
    simp [Kondo.once,Bill.fee,hi,hj]
  rw [block_P_miss ha hi,mul_zero,gauge_zero]
  by_cases hj : I j = 0 <;> simp [Kondo.once,Bill.fee,hi,hj]

theorem Cluster.post_block (hc : Cluster o C) (h : i ≠ j) :
    P i * P j * post C i j = P i * P j := by
  rw [P_comm h,mul_assoc,hc.post_hide,← mul_assoc,mul_sub,mul_one,hc.one_dst,sub_zero]

theorem Window.twice (hw : Window d s C i j) (hc : Cluster o C) :
    Cover d i j (P i * P j * Kondo.post C i j) twice := by
  intro I A ha
  rw [hc.post_block hw.ne,mul_assoc]
  by_cases hj : I j = 0
  · rw [kept_P ha hj]
    by_cases hi : I i = 0
    · rw [kept_P ha hi,gauge_col _ ha]
      simp [Kondo.twice,Bill.fee,hi,hj]
    rw [block_P_miss ha hi,gauge_zero]
    simp [Kondo.twice,Bill.fee,hi,hj]
  rw [block_P_miss ha hj,mul_zero,gauge_zero]
  by_cases hi : I i = 0 <;> simp [Kondo.twice,Bill.fee,hi,hj]

theorem control_cut (v : d.Valid) (V : Type) [Fintype V] :
    Control d.w (1-block (0 : Pattern V)) 1 := by
  intro X
  rw [one_mul]
  apply sum_le_sum
  intro I _
  rw [← mul_assoc,mul_sub,mul_one]
  by_cases hi : I = 0
  · subst I
    rw [block_sq,sub_self,zero_mul,vnorm_zero,mul_zero]
    exact mul_nonneg (v.nonneg _) (vnorm_nn _)
  rw [block_orth hi,sub_zero]

theorem Cover.cut {f : Bill} (hc : Cover d i j F f) (v : d.Valid) :
    Cover d i j ((1-block 0)*F) f := by
  intro I A ha
  rw [mul_assoc]
  exact (control_cut v V _).trans (by rw [one_mul]; exact hc I A ha)

end Kondo
