module

public import Kondo.Shares

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


theorem Cover.QQ_full (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) :
    gaugeSum d.w (F * (bond o i j * A)) ≤
    d.w I * (d.QQ s * vacNorm (etaProj i j * A)) := by
  apply extend_pay v.toValid I h (hc.SS v.toValid h (bond_far ho i j ha)
    (bond_to_occ ho h ha hi) (by rw [bond_symm]; exact bond_to_occ ho h.symm ha hj))
  simpa [hi,hj,usual,Tariff.edge,rate,v.q_mul] using
    (qq_shares ho h ha hi hj).price v (vnorm_nn _)

theorem Cover.QQ_price (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) : Paid d o i j F I A (d.QQ s) := by
  rw [Paid,mul_left_comm]
  have he := (QQ_fraction ho h (A := A)
    (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi])).1
  exact (hc.QQ_full v ho h ha hi hj).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he v.qq_nn) (v.nonneg _))

theorem Cover.QQ_hide (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) : Paid d o i j F I A (49/20) := by
  have he := (QQ_fraction ho h (A := A)
    (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi])).1
  apply hc.dual_price v.toValid ho h ha hi hj
  simp [once]
  apply ((qq_shares ho h ha hi hj).skip_left v (vnorm_nn _)).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) v.hy.le

theorem Cover.QQ_block (hc : Cover d i j F twice) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) : Paid d o i j F I A (1/d.y) := by
  have he := (QQ_fraction ho h (A := A)
    (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi])).1
  apply hc.dual_price v ho h ha hi hj
  have := v.hy
  simp [twice]
  apply ((qq_shares ho h ha hi hj).skip_both (vnorm_nn _)).trans
  exact he.trans (le_of_eq (by field_simp))

theorem Cover.QQ_free (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) (hf : Independent o i j I A) :
    Paid d o i j F I A d.indie := by
  obtain ⟨hp,hm,ht,hu⟩ := fourth ho h ha hi hj hf
  apply hc.dual_price v.toValid ho h ha hi hj
  simp only [usual,ht,hu,hp,one_mul]
  linarith only [mul_le_mul_of_nonneg_right v.indie_le (vnorm_nn A),
    mul_le_mul_of_nonneg_left hm (mul_pos v.u_pos v.hx).le]

theorem Cover.QQ_hide_free (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) (hf : Independent o i j I A) :
    Paid d o i j F I A 1 := by
  obtain ⟨hp,hm,_⟩ := fourth ho h ha hi hj hf
  apply hc.dual_price v.toValid ho h ha hi hj
  simp [once,hp]
  have hh := v.skipPair
  have := v.hy
  field_simp at hh
  linarith only [mul_le_mul_of_nonneg_left hm v.hx.le,
    mul_le_mul_of_nonneg_right (show 1+s+rt*d.x ≤ 4*d.y by linarith [v.hi]) (vnorm_nn A)]

theorem Cover.QQ_block_free (hc : Cover d i j F twice) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) (hf : Independent o i j I A) :
    Paid d o i j F I A (1/(4*d.y)) := by
  apply hc.dual_price v ho h ha hi hj
  have := v.hy
  simp [twice,(fourth ho h ha hi hj hf).pp]
  exact le_of_eq (by field_simp)

end Kondo
