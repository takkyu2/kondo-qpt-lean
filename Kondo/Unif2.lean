module

public import Kondo.TransVanish

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {F : Pt → ℝ} {B b : ℝ}

/-- A hypothesis on convolutions of *differences*, tested on finite sets. -/
def Near (F : Pt → ℝ) (ε K : ℝ) : Prop :=
  ∃ f, Grad f K ∧ ∀ y, |F y - f y| ≤ ε

theorem choose_scale (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R : ℕ, 0 < R ∧ 4*K/R < ε := by
  have ht : Tendsto (fun n : ℕ => 4*K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  exact ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds he))).exists

theorem distance_limit (hu : ∀ y, |F y| ≤ B)
    (hb : Tendsto (fun n => smear n F 0) atTop (𝓝 b))
    (h : ∀ ε : ℝ, 0 < ε → ∃ K, Near F ε K) :
    Tendsto F cofinite (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,f,hg,hf⟩ := h (ε/8) (by positivity)
  obtain ⟨R,hR,hr⟩ := choose_scale K (show 0 < ε/8 by positivity)
  have hs := slow_avg hg.vanish hR
  have ht := Metric.tendsto_nhds.mp hs _ (show 0 < ε/8 by positivity)
  filter_upwards [ht] with x hx
  rw [Real.dist_eq,sub_zero,abs_lt] at hx
  have hm := smooth_diff hR hf x
  have hn := hg.control.uniform hu hf hb hR x
  have hv := hf x
  rw [Real.dist_eq,abs_lt]
  rw [abs_le] at hm hn hv
  constructor <;> linarith

/-- A common gradient estimate prevents loss of the zero-mode mass on
taking a pointwise limit, even when the error is made small only after
the thermodynamic and large-distance limits. -/
theorem stable_mass (Y : ℕ → Pt → ℝ) (c : ℕ → ℝ)
    (hy : ∀ i, Tendsto (fun n => smear n (Y i) 0) atTop (𝓝 (c i)))
    (hl : ∀ x, Tendsto (fun i => Y i x) atTop (𝓝 (F x)))
    (hb : Tendsto (fun n => smear n F 0) atTop (𝓝 b))
    (h : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ i, Near (Y i) ε K) :
    Tendsto c atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨K,hk⟩ := h (ε/8) (by positivity)
  have ht : Tendsto (fun n : ℕ => 4*K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨R,hR,hr,hs⟩ := ((eventually_gt_atTop 0).and
    ((ht.eventually (gt_mem_nhds (show 0 < ε/8 by positivity))).and
      (Metric.tendsto_nhds.mp hb _ (show 0 < ε/8 by positivity)))).exists
  have hm : Tendsto (fun i => smear R (Y i) 0) atTop (𝓝 (smear R F 0)) :=
    avg_limit R (fun i x => meanSq R (fun y => Y i (0+x-y))) fun x =>
      avg_limit R (fun i y => Y i (0+x-y)) fun _ => hl _
  filter_upwards [Metric.tendsto_nhds.mp hm _ (show 0 < ε/8 by positivity)] with i hi
  obtain ⟨f,hg,hf⟩ := hk i
  have hn := abs_le.mp (hg.control.approx hR 0 hf (hy i))
  change 4*K/(R:ℝ) < ε/8 at hr
  rw [Real.dist_eq,abs_lt] at hi hs ⊢
  constructor <;> linarith

end Plane

end Kondo
