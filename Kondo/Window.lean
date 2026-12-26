module

public import Kondo.Endpoints
public import Kondo.Average

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}


theorem side_total (w : Pattern V → ℝ) (C : Table V) (i j : V) :
    ∑ I ∈ side i j, units (I i)*amount w C I = singleEnd w C i j := by
  rw [side,hits,Finset.sum_filter,singleEnd]
  apply sum_congr rfl
  intro I _
  by_cases he : I i = 0 <;> simp [he]

theorem joint_total (w : Pattern V → ℝ) (C : Table V) (i j : V) :
    ∑ I ∈ joint i j, units (I i)*amount w C I = shared w C i j := by
  rw [joint_symm,joint,hits,Finset.sum_filter,shared]
  apply sum_congr rfl
  intro I _
  by_cases he : I i = 0 <;> simp [he]

theorem single_add (v : d.Valid) (C D : Table V) (i j : V) :
    singleEnd d.w (C+D) i j ≤ singleEnd d.w C i j + singleEnd d.w D i j := by
  rw [singleEnd,singleEnd,singleEnd,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (amount_add (v.factor _) _ _ _) (units_nn _)

theorem shared_add (v : d.Valid) (C D : Table V) (i j : V) :
    shared d.w (C+D) i j ≤ shared d.w C i j + shared d.w D i j := by
  rw [shared,shared,shared,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (amount_add (v.factor _) _ _ _) (units_nn _)

structure Window (d : Tariff) (s : ℝ) (C : Table V) (i j : V) : Prop where
  ne : i ≠ j
  band : d.Band s
  left : singleEnd d.w C i j ≤ s
  right : singleEnd d.w C j i ≤ s
  both : shared d.w C i j ≤ d.rad-s
  rev : shared d.w C j i ≤ d.rad-s

theorem Window.swap (hw : Window d s C i j) : Window d s C j i :=
  ⟨hw.ne.symm,hw.band,hw.right,hw.left,hw.rev,hw.both⟩

theorem control_subfamily (v : d.Valid) (ho : Function.Injective o) (hc : Cluster o C)
    (S : Finset (Pattern V)) (hi : ∀ I ∈ S, I i ≠ 0) :
    Control d.w (∑ I ∈ S, C I) (∑ I ∈ S, units (I i)*amount d.w C I) := by
  apply Control.sum (v.factor _)
  intro I hI
  apply Control.mono (v.factor _) ((hc.pure I).control ho (v.factor _))
  exact le_mul_of_one_le_left (amount_nn (v.factor _) C I) (units_ge (hi I hI))

theorem Window.one (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Control d.w (oneEnd C i j) s := by
  have he := control_subfamily hw.band.toValid ho hc (side i j)
    (i := i) (fun _ h => (side_iff.mp h).1)
  rw [side_total] at he
  exact he.mono (hw.band.factor _) hw.left

theorem Window.two (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Control d.w (twoEnds C i j) (d.rad-s) := by
  have he := control_subfamily hw.band.toValid ho hc (joint i j)
    (i := i) (fun _ h => (joint_iff.mp h).1)
  rw [joint_total] at he
  exact he.mono (hw.band.factor _) hw.both

theorem Window.post_extra (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Control d.w (post C i j - 1) (d.space s-1) := by
  have h1 := hw.one ho hc
  have h2 := hw.swap.one ho hc
  have h3 := hw.two ho hc
  have h4 := h1.compose h2 hw.band.nn
  have hf := hw.band.factor V
  rw [show post C i j - 1 = -oneEnd C i j - oneEnd C j i - twoEnds C i j +
      oneEnd C i j * oneEnd C j i by rw [post]; abel]
  apply Control.mono hf (((h1.neg.sub hf h2).sub hf h3).add hf h4)
  exact le_of_eq (by unfold Tariff.space; ring)

theorem Window.post (hw : Window d s C i j) (ho : Function.Injective o)
    (hc : Cluster o C) : Control d.w (post C i j) (d.space s) := by
  simpa using (hw.post_extra ho hc).add (hw.band.factor _) (Control.one _)

theorem block_P_miss (hx : block I * X = X) (hi : I i ≠ 0) : P i * X = 0 := by
  conv_lhs => rw [← hx]
  rw [← mul_assoc,P_block,ite_eq_right hi,zero_mul]

theorem Cluster.no_one (hc : Cluster o C) (j : V) (hx : block I * X = X) (hi : I i ≠ 0) :
    oneEnd C i j * X = 0 := by rw [← hc.one_src i j,mul_assoc,block_P_miss hx hi,mul_zero]

theorem Cluster.no_two (hc : Cluster o C) (j : V) (hx : block I * X = X) (hi : I i ≠ 0) :
    twoEnds C i j * X = 0 := by rw [← hc.two_src i j,mul_assoc,block_P_miss hx hi,mul_zero]

theorem Cluster.post_live (ho : Function.Injective o) (hc : Cluster o C) (j : V)
    (hx : block I * X = X) (hi : I i ≠ 0) :
    post C i j * X = (1-oneEnd C j i) * X := by
  rw [post,add_mul,sub_mul,sub_mul,sub_mul,hc.no_one j hx hi,
    hc.no_two j hx hi,(hc.ends_comm ho i j).eq,mul_assoc,hc.no_one j hx hi,
    mul_zero,add_zero,sub_zero,sub_zero,sub_mul]

theorem Cluster.pre_live (ho : Function.Injective o) (hc : Cluster o C) (j : V)
    (hx : block I * X = X) (hi : I i ≠ 0) :
    pre C i j * X = X + oneEnd C j i * X := by
  simp only [pre,add_mul,one_mul,hc.no_one j hx hi,hc.no_two j hx hi,
    (hc.ends_comm ho i j).eq,mul_assoc,mul_zero,add_zero]

end Kondo
