module

public import Kondo.PostCost

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


theorem gauge_right_vac (w : Pattern V → ℝ) (X : Op V) :
    gaugeSum w (X * block 0) = gaugeSum w X := by
  simp only [gaugeSum,← mul_assoc,vnorm_vac]

theorem collect_vac (v : d.Valid) (_hc : Cluster o C)
    (S : Finset (Pattern V)) (k : Pattern V → ℝ)
    (hp : ∀ I ∈ S, Paid d o i j F I (C I * block 0) (k I)) :
    gaugeSum d.w (F * (bond o i j * ∑ I ∈ S, C I)) ≤
      ∑ I ∈ S, k I*amount d.w C I := by
  rw [Finset.mul_sum,Finset.mul_sum]
  apply (gauge_sum v.nonneg _ _).trans
  apply sum_le_sum
  intro I hi
  have he := hp I hi
  rw [Paid,← mul_assoc (bond o i j),← mul_assoc F,gauge_right_vac,vnorm_vac] at he
  exact he

theorem collect_one (v : d.Valid) (hc : Cluster o C)
    (hp : ∀ I : Pattern V, ∀ X : Op V, block I * X = X → I i ≠ 0 → I j = 0 →
      Paid d o i j F I X (units (I i)*a)) :
    gaugeSum d.w (F * (bond o i j * oneEnd C i j)) ≤ a*singleEnd d.w C i j := by
  apply (collect_vac (i := i) (j := j) v hc (side i j) (fun I => units (I i)*a)
    (fun I hI => hp _ _ (hc.pure I).on_vac (side_iff.mp hI).1 (side_iff.mp hI).2)).trans
  rw [← side_total,Finset.mul_sum]
  exact sum_le_sum fun I _ => le_of_eq (by ring)

theorem collect_joint (v : d.Valid) (hc : Cluster o C)
    (hp : ∀ I : Pattern V, ∀ X : Op V, block I * X = X → I i ≠ 0 → I j ≠ 0 →
      Paid d o i j F I X (units (I i)*a)) :
    gaugeSum d.w (F * (bond o i j * twoEnds C i j)) ≤ a*shared d.w C i j := by
  apply (collect_vac (i := i) (j := j) v hc (joint i j) (fun I => units (I i)*a)
    (fun I hI => hp _ _ (hc.pure I).on_vac (joint_iff.mp hI).1 (joint_iff.mp hI).2)).trans
  rw [← joint_total,Finset.mul_sum]
  exact sum_le_sum fun I _ => le_of_eq (by ring)

theorem collect_fan (v : d.Band s) (ho : Function.Injective o) (hc : Cluster o C)
    (h : i ≠ j) (hf : Cover d i j F (usual d s)) :
    gaugeSum d.w (F * (bond o i j * twoEnds C i j)) ≤ fanPay d C i j :=
  collect_vac v.toValid hc (joint i j) _
    fun I hI => hf.fan v ho h (hc.pure I).on_vac (joint_iff.mp hI).1 (joint_iff.mp hI).2

theorem collect_mixed {K : V → V → ℝ} (v : d.Valid) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : η i ≠ 0) (h : i ≠ j)
    (hx : block J * X = X) (_hj : J j ≠ 0) (hn : 0 ≤ a)
    (hp : ∀ I : Pattern V, ∀ Y : Op V, block I * Y = Y → I i ≠ 0 →
      I j = J j → Independent o i j I Y → Paid d o i j F I Y (units (I i)*a)) :
    gaugeSum d.w (F * (bond o i j * (oneEnd C i j * X))) ≤
      a * singleEnd d.w C i j * (d.w J*vacNorm X) := by
  rw [oneEnd,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,
    ← side_total,Finset.mul_sum,Finset.sum_mul]
  apply (gauge_sum v.nonneg _ _).trans
  apply sum_le_sum
  intro I hI
  obtain ⟨hi,hj'⟩ := side_iff.mp hI
  have hq : (overlay I J) i = I i := by simp [overlay,hi]
  have hf := independent_product ho h he (hc.1.pure I) (hc.leg ho I) hi hj' hx
  have hh := hp _ _ ((hc.1.pure I).on_block hx) (by rw [hq]; exact hi)
    (by simp [overlay,hj']) hf
  have hb := (hc.1.pure I).control ho (v.factor V) X
  rw [gauge_col _ ((hc.1.pure I).on_block hx),gauge_col _ hx] at hb
  rw [Paid,hq] at hh
  apply hh.trans
  apply (mul_le_mul_of_nonneg_left hb (mul_nonneg (units_nn _) hn)).trans
  exact le_of_eq (by unfold amount; ring)

theorem collect_both {K : V → V → ℝ} (v : d.Valid) (ho : Function.Injective o)
    (hc : SymmetricTable o K η C) (he : η i ≠ 0) (h : i ≠ j) (hn : 0 ≤ a)
    (hp : ∀ I : Pattern V, ∀ Y : Op V, block I * Y = Y → I i ≠ 0 → I j ≠ 0 →
      Independent o i j I Y → Paid d o i j F I Y (units (I i)*units (I j)*a)) :
    gaugeSum d.w (F * (bond o i j * (oneEnd C i j * oneEnd C j i))) ≤
      a * singleEnd d.w C i j * singleEnd d.w C j i := by
  rw [← gauge_right_vac,show oneEnd C j i = ∑ J ∈ side j i, C J from rfl]
  simp only [mul_assoc, Finset.sum_mul,Finset.mul_sum]
  apply (gauge_sum v.nonneg _ _).trans
  rw [← side_total d.w C j i,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro J hj
  have hu := (side_iff.mp hj).1
  have hh := collect_mixed (C := C) (F := F) v ho hc he h (hc.1.pure J).on_vac hu
    (mul_nonneg (units_nn (J j)) hn) (by
      intro I Y hy hi ht hf
      rw [← mul_assoc,← ht]
      exact hp I Y hy hi (by rw [ht]; exact hu) hf)
  rw [vnorm_vac] at hh
  apply hh.trans
  exact le_of_eq (by unfold amount; ring)

end Kondo
