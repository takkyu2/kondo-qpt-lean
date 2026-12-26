module

public import Kondo.Error

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


theorem drive_cut (o : V → ℕ) (g u : ℝ) (X : Op V) :
    drive o g u ((1-block 0) * X) = drive o g u X := by
  funext I
  rw [drive,drive]
  split
  · rfl
  · rename_i hi
    rw [piece,piece,← mul_assoc,mul_sub,mul_one,block_orth hi,sub_zero]

theorem seed_defect (o : V → ℕ) (K : V → V → ℝ) (g u : ℝ) (C : Table V) :
    kt o K g u C - seed o K g u = drive o g u (stepError C (kinetic o K)) := by
  rw [kt,seed_eq,drive_sub,stepError,drive_cut]

theorem error_split (o : V → ℕ) (hs : ∀ i j, K i j = K j i) (C : Table V) :
    stepError C (kinetic o K) =
      ∑ i, ∑ j, (K i j / 2) • stepError C (bond o i j) := by
  simp only [kinetic_bond o hs,stepError,dressed,dress_sum,dress_smul,
    ← sum_sub_distrib,← smul_sub,Finset.mul_sum,mul_smul_comm]

namespace Setting

variable [Nonempty M] (H : Setting d o K next η g u)
include H

theorem row_error (hc : C ∈ seedBall d o K η g u) (i : V) :
    ∑ j, |K i j| * gaugeSum d.w (stepError C (bond o i j)) ≤ d.z*((9/2)*d.r) := by
  obtain ⟨s,p⟩ := H.split hc i
  let S := univ.image (next i)
  have hs (j : V) (hj : j ∈ S) : K i j ≠ 0 := by
    obtain ⟨a,_,rfl⟩ := mem_image.mp hj
    exact H.graph.adj i a
  have he : i ∉ S := fun h => hs i h (H.graph.noLoop i)
  have hz : (S.card:ℝ) = d.z := by
    rw [show S = univ.image (next i) from rfl,card_image_of_injective _
      (H.graph.simple i),card_univ,H.degree]
  have hfan := fan_sum H.valid S he hz (C-seed o K g u)
    (H.tail_sym hc).1 (p.localBound i) (a := d.m-s)
    (fun j hj => p.share i j (hs j hj))
  have hh : ∑ j, |K i j| * gaugeSum d.w (stepError C (bond o i j)) =
      ∑ j ∈ S, gaugeSum d.w (stepError C (bond o i j)) := by
    rw [H.graph.row i (fun j => gaugeSum d.w (stepError C (bond o i j)))]
    unfold S
    rw [sum_image (H.graph.simple i).injOn]
  rw [hh]
  apply (sum_le_sum (s := S) (fun j hj => H.local_error hc (hs j hj) p)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hz]
  linarith only [hfan,mul_le_mul_of_nonneg_left p.band.bulk_le H.valid.z_pos.le]

theorem total_error (hc : C ∈ seedBall d o K η g u) :
    gaugeSum d.w (stepError C (kinetic o K)) ≤ g*((3/4)*Fintype.card V*d.r) := by
  have hr (i : V) : gaugeSum d.w (∑ j, (K i j/2) • stepError C (bond o i j)) ≤
      (1/2)* (d.z*((9/2)*d.r)) := by
    apply (gauge_sum H.valid.nonneg _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.row_error hc i)
      (by norm_num : (0:ℝ) ≤ 1/2))
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j _
    rw [gauge_scale,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  rw [error_split o H.graph.refl]
  apply (gauge_sum H.valid.nonneg _ _).trans
  apply (sum_le_sum (fun i _ => hr i)).trans
  rw [sum_const,nsmul_eq_mul,card_univ]
  apply le_trans _ (mul_le_mul_of_nonneg_right H.strong (mul_nonneg (by positivity) H.valid.hr))
  exact le_of_eq (by ring)

theorem inward (hc : C ∈ seedBall d o K η g u) :
    kt o K g u C ∈ seedBall d o K η g u := by
  refine ⟨hc.1.map H.inj H.graph.refl H.colors _ _,?_⟩
  rw [seed_defect]
  exact le_of_mul_le_mul_left
    ((drive_le o (H.valid.factor _) H.positive H.rep _).trans (H.total_error hc)) H.positive

theorem gap : Insulator (Kondo.H o K g u) (g-d.z*(59/20)) u := by
  have hm : d.z*(59/20) < g := by linarith [H.strong,H.valid.z_pos]
  exact solve_gap H.inj (H.valid.factor _) H.positive H.rep H.graph.refl hm
    (H.graph.seed_compact H.valid H.inj H.colors H.degree H.strong H.rep)
    ⟨_,seed_mem H.valid H.inj H.graph.refl H.colors _ _⟩ (fun _ hc => hc.1.good)
    (fun _ hc _ hd => seed_mid H.valid hc hd)
    (fun _ hc => ⟨H.inward hc,H.quotient hc⟩)

end Setting

end Kondo
