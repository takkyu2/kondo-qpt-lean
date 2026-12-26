module

public import Kondo.Setup

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


def stepError (C : Table V) (X : Op V) := (1-block 0) * (dressed C X - X)

theorem Cluster.err (ho : Function.Injective o) (hc : Cluster o C) (h : i ≠ j)
    (w : Pattern V → ℝ) :
    gaugeSum w (stepError C (bond o i j)) =
    gaugeSum w (trimmed C i j * (bond o i j * (pre C i j - 1))) := by
  have he : (dressed C (bond o i j) - bond o i j) * block 0 =
      post C i j * (bond o i j * (pre C i j - 1)) * block 0 := by
    rw [hc.edge_dress ho,sub_mul,mul_sub,mul_one,mul_sub,sub_mul,mul_assoc _ (bond o i j),
      mul_assoc (post C i j) (bond o i j) (block 0),hc.post_blank ho h]
  rw [← gauge_right_vac,stepError,mul_assoc,he,trimmed,← mul_assoc,← mul_assoc,gauge_right_vac]

theorem err_sum (v : d.Valid) (ho : Function.Injective o) (hc : Cluster o C)
    (h : i ≠ j)
    (hl : gaugeSum d.w (trimmed C i j * (bond o i j * oneEnd C i j)) ≤ a)
    (hr : gaugeSum d.w (trimmed C i j * (bond o i j * oneEnd C j i)) ≤ b)
    (ht : gaugeSum d.w (trimmed C i j * (bond o i j * twoEnds C i j)) ≤ c)
    (hs : gaugeSum d.w (trimmed C i j * (bond o i j * (oneEnd C i j * oneEnd C j i))) ≤ t) :
    gaugeSum d.w (stepError C (bond o i j)) ≤ a+b+c+t := by
  rw [hc.err ho h,show pre C i j - 1 =
    oneEnd C i j + oneEnd C j i + twoEnds C i j + oneEnd C i j * oneEnd C j i
      by rw [pre]; abel]
  simp only [mul_add]
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add _ hs
  apply (gauge_add v.nonneg _ _).trans
  apply add_le_add _ ht
  exact (gauge_add v.nonneg _ _).trans (add_le_add hl hr)

namespace Setting

variable (H : Setting d o K next η g u)
include H

theorem front_estimate (hc : C ∈ seedBall d o K η g u) (h : K i j ≠ 0)
    (p : Partitioned d K C (C-seed o K g u) s)
    (hf : Cover d i j F (usual d s)) :
    gaugeSum d.w (F * (bond o i j * oneEnd C i j)) ≤
    d.b*d.mixQ s + d.single*(s-d.b) := by
  let D := C-seed o K g u
  have hd : Cluster o D := (H.tail_sym hc).1
  have hx := seed_front_only H.inj H.graph H.degree H.strong H.rep h p.band hf
  have hy := collect_one H.valid hd
    (fun _ _ ha hi hj => hf.front p.band H.inj (H.graph.edge_ne h) ha hi hj)
  have hu : oneEnd C i j = oneEnd (seed o K g u) i j + oneEnd D i j := by
    rw [← one_add,show seed o K g u + D = C by unfold D; abel]
  rw [hu,mul_add,mul_add]
  exact (gauge_add H.valid.nonneg _ _).trans (add_le_add hx
    (hy.trans (mul_le_mul_of_nonneg_left (p.alone i j h) H.valid.single_nn)))

theorem joint_estimate (hc : C ∈ seedBall d o K η g u) (h : K i j ≠ 0)
    (p : Partitioned d K C (C-seed o K g u) s) :
    gaugeSum d.w (trimmed C i j * (bond o i j * twoEnds C i j)) ≤
      d.c*d.first s + fanPay d (C-seed o K g u) i j := by
  let D := C-seed o K g u
  have hw := p.win i j h
  have hx := hw.return_budget H.inj hc.1.1 H.graph h H.strong H.rep
  have hy := collect_fan p.band H.inj (H.tail_sym hc).1 hw.ne (hw.trim H.inj hc.1.1)
  have hu : twoEnds C i j = twoEnds (seed o K g u) i j + twoEnds D i j := by
    rw [← two_add,show seed o K g u + D = C by unfold D; abel]
  rw [hu,mul_add,mul_add]
  exact (gauge_add H.valid.nonneg _ _).trans (add_le_add hx hy)

theorem double_estimate (hc : C ∈ seedBall d o K η g u) (h : K i j ≠ 0)
    (p : Partitioned d K C (C-seed o K g u) s) :
    gaugeSum d.w (trimmed C i j * (bond o i j * (oneEnd C i j * oneEnd C j i))) ≤
      s^2*d.indie := by
  have hw := p.win i j h
  have hf := hw.trim H.inj hc.1.1
  have he := collect_both H.valid H.inj hc.1 (H.sign i) hw.ne H.valid.indie_nn
    (fun _ _ ha hi hj hh => hf.separate p.band H.inj hw.ne ha hi hj hh)
  have hm := mul_le_mul hw.left hw.right (single_nn (H.valid.factor _) C _ _) p.band.nn
  rw [sq,mul_comm _ d.indie]
  rw [mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_left hm H.valid.indie_nn)

theorem local_error (hc : C ∈ seedBall d o K η g u) (h : K i j ≠ 0)
    (p : Partitioned d K C (C-seed o K g u) s) :
    gaugeSum d.w (stepError C (bond o i j)) ≤
      d.bulk s - ((d.m-s)*d.ell+d.r*d.beta) + fanPay d (C-seed o K g u) i j := by
  have hw := p.win i j h
  have hf := hw.trim H.inj hc.1.1
  have hr := H.front_estimate hc (i := j) (j := i)
    (by rw [H.graph.refl j i]; exact h) p hf.usual_rev
  rw [bond_symm] at hr
  apply (err_sum H.valid H.inj hc.1.1 hw.ne (H.front_estimate hc h p hf) hr
    (H.joint_estimate hc h p) (H.double_estimate hc h p)).trans
  exact le_of_eq (by unfold Tariff.bulk; ring)

end Setting

end Kondo
