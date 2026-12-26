module

public import Kondo.Cohere

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

variable {W : Site → Site → ℝ} {b : ℝ}

theorem forget_side : Tendsto (fun i : Site => i.2) cofinite cofinite := by
  intro s hs
  apply mem_cofinite.mpr
  exact ((Set.finite_univ (α := Bool)).prod (mem_cofinite.mp hs)).subset
    (fun _ h => ⟨Set.mem_univ _,h⟩)

theorem Approx.distance (h : Approx (table W)) (hp : Periodic W) (hw : SpinForm W)
    (hb : Tendsto (fun n => smear n (honeyCell W) 0) atTop (𝓝 b)) (i : Site) :
    Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b) := by
  have hc : Tendsto (honeyCell W) cofinite (𝓝 b) := by
    apply distance_limit (cell_bound hw) hb
    intro ε he
    obtain ⟨K,hk⟩ := h ε he
    rw [cell_mix]
    exact ⟨_,hk.mix⟩
  have hx : Tendsto (fun j : Site => i.2-j.2) cofinite cofinite :=
    (show Function.Injective (fun x : Pt => i.2-x) from fun _ _ => sub_right_inj.mp)
      |>.tendsto_cofinite.comp forget_side
  have ht (t : Bool) := (h.all_pairs hp hw hc i.1 t).comp hx
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp (ht true) _ he,
    Metric.tendsto_nhds.mp (ht false) _ he] with j ht' hf'
  obtain ⟨s,x⟩ := i
  obtain ⟨t,y⟩ := j
  rw [hp.diff]
  cases t
  · exact hf'
  exact ht'

theorem Approx.transfer (h : Approx (table W)) (hp : Periodic W) (hw : SpinForm W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧
      Tendsto (fun n => smear n (honeyCell W) 0) atTop (𝓝 b) ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ ε K, CanTest (table W) ε K → ∀ R : ℕ, 0 < R →
        0 ≤ smear R (honeyCell W) 0 - b ∧
        smear R (honeyCell W) 0 - b ≤ 8*K/R + 2*ε := by
  obtain ⟨c,h0,h1,h2,hc⟩ := variance_limit hw hp
  refine ⟨c,h0,h1,hc,h.distance hp hw hc,fun ε K he R hr => ⟨sub_nonneg.mpr (h2 R hr),?_⟩⟩
  obtain ⟨f,hg,hf⟩ := he.mix
  rw [cell_mix] at hc ⊢
  exact ((le_abs_self _).trans (hg.control.approx hr 0 hf hc)).trans_eq (by ring)

theorem stable (Y : ℕ → Site → Site → ℝ) (c : ℕ → ℝ)
    (hy : ∀ i, Tendsto (fun n => smear n (honeyCell (Y i)) 0) atTop (𝓝 (c i)))
    (hl : ∀ x y, Tendsto (fun i => Y i x y) atTop (𝓝 (W x y)))
    (hb : Tendsto (fun n => smear n (honeyCell W) 0) atTop (𝓝 b))
    (h : ∀ ε : ℝ, 0 < ε → ∃ K, ∀ i, CanTest (table (Y i)) ε K) :
    Tendsto c atTop (𝓝 b) := by
  apply stable_mass (fun i => honeyCell (Y i)) c hy _ hb
  · intro ε he
    obtain ⟨K,hk⟩ := h ε he
    exact ⟨2*K,fun i => by rw [cell_mix]; exact (hk i).mix⟩
  intro x
  unfold honeyCell
  exact tendsto_finsetSum univ fun s _ =>
    tendsto_finsetSum univ fun t _ => (hl (s,x) (t,0)).const_mul _

end Plane

end Kondo
