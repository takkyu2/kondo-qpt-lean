module

public import Kondo.Walk2

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {f : Pt → ℝ} {A : ℝ} {R : ℕ}

theorem avg_limit {α : Type} {l : Filter α} (m : ℕ) (q : α → Pt → ℝ)
    (he : ∀ x, Tendsto (fun n => q n x) l (𝓝 (f x))) :
    Tendsto (fun n => meanSq m (q n)) l (𝓝 (meanSq m f)) :=
  (tendsto_finsetSum (square m) (fun x _ => he x)).div_const _

theorem shift_vanish (h : ∀ x, |f x| ≤ A) (y : Pt) :
    Tendsto (fun n : ℕ => smear n f y - smear n f 0) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2*A/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hy := ht.const_mul (taxicab y)
  rw [mul_zero] at hy
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hy.neg) hy
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have he := (edge_smooth h hn).shift 0 y
    rw [zero_add] at he
    exact (abs_le.mp he).1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := (edge_smooth h hn).shift 0 y
  rw [zero_add] at he
  exact (abs_le.mp he).2

theorem smooth_vanish (h : ∀ x, |f x| ≤ A) (hR : 0 < R) :
    Tendsto (fun n : ℕ => smear n (smear R f) 0 - smear n f 0) atTop (𝓝 0) := by
  have ht := avg_limit (f := fun _ => 0) R (fun n y =>
    meanSq R fun z => smear n f (0+y-z) - smear n f 0) fun y => by
      simpa only [avg_const hR] using avg_limit (f := fun _ => 0) R
        (fun n z => smear n f (0+y-z) - smear n f 0) (fun _ => shift_vanish h _)
  simp only [avg_sub,avg_const hR] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  exact congrArg (· - smear n f 0) (smooth_comm R n f 0)

/-- A covariance has its largest autocorrelation at zero displacement.
The infinite square average is the infimum of the finite square averages. -/
theorem mean_limit (h : ∀ x, |f x| ≤ A)
    (h0 : ∀ m : ℕ, 0 < m → 0 ≤ smear m f 0)
    (hm : ∀ m : ℕ, 0 < m → ∀ x, smear m f x ≤ smear m f 0) :
    ∃ b, 0 ≤ b ∧ (∀ m : ℕ, 0 < m → b ≤ smear m f 0) ∧
      Tendsto (fun n : ℕ => smear n f 0) atTop (𝓝 b) := by
  let S : Set ℝ := {r | ∃ m : ℕ, 0 < m ∧ smear m f 0 = r}
  have hs : S.Nonempty := ⟨_,1,by decide,rfl⟩
  have hl : ∀ x ∈ S, 0 ≤ x := by
    rintro _ ⟨m,hp,rfl⟩
    exact h0 m hp
  have hb (m : ℕ) (hp : 0 < m) : sInf S ≤ smear m f 0 :=
    csInf_le (show BddBelow S from ⟨0,hl⟩) ⟨m,hp,rfl⟩
  refine ⟨sInf S,le_csInf hs hl,hb,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨_,⟨m,hp,rfl⟩,hx⟩ := exists_lt_of_csInf_lt hs
    (show sInf S < sInf S + ε/2 from lt_add_of_pos_right _ (half_pos he))
  have hh := Metric.tendsto_nhds.mp (smooth_vanish h hp) _ (half_pos he)
  filter_upwards [hh,eventually_gt_atTop 0] with n hn hn'
  have hu : smear n (smear m f) 0 ≤ smear m f 0 := by
    exact (avg_mono n (h := fun _ => meanSq n (fun _ => smear m f 0))
      (fun _ _ => avg_mono n (fun _ _ => hm m hp _))).trans_eq
        (by simp only [avg_const hn'])
  rw [Real.dist_eq,sub_zero,abs_lt] at hn
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hb _ hn'))]
  linarith

end Plane

end Kondo
