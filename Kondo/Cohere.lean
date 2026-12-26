module

public import Kondo.Edge2
public import Kondo.CellLimit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

namespace Plane

def table (W : Site → Site → ℝ) : Table := fun s t x =>
  honeySign (s,x) * honeySign (t,0) * W (s,x) (t,0)

variable {W : Site → Site → ℝ} {X : Table} {ε K : ℝ}

theorem cell_mix (W : Site → Site → ℝ) : honeyCell W = mix (table W) := by
  funext x
  simp only [honeyCell,Fintype.sum_bool,mix,table]
  ring

theorem Periodic.flip (hp : Periodic W) (hw : SpinForm W) (s t : Bool) (x : Pt) :
    table W s t x = table W t s (-x) := by
  unfold table
  rw [hw.2.1,hp.diff t s 0 x,zero_sub]
  simp only [honeySign]
  ring

def CanTest (X : Table) (ε K : ℝ) : Prop :=
  ∃ Z, Edges Z K ∧ Close X Z ε

def Approx (X : Table) : Prop := ∀ ε : ℝ, 0 < ε → ∃ K, CanTest X ε K

theorem CanTest.mix (h : CanTest X ε K) : Near (Plane.mix X) ε (2*K) := by
  obtain ⟨Z,hg,hz⟩ := h
  exact ⟨_,hg.mix,hz.mix⟩

theorem Approx.first (h : Approx X) (s s' t : Bool) :
    Tendsto (fun x => X s t x - X s' t x) cofinite (𝓝 0) := by
  have he : Tendsto (fun x => X false t x - X true t x) cofinite (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hd
    obtain ⟨_,Z,hs,hz⟩ := h (δ/4) (by positivity)
    have hh := Metric.tendsto_nhds.mp (hs.2 t).1.vanish _ (show 0 < δ/4 by positivity)
    filter_upwards [hh] with x hx
    rw [Real.dist_eq,sub_zero,abs_lt] at hx ⊢
    constructor <;> linarith [abs_le.mp (hz true t x),abs_le.mp (hz false t x)]
  cases s <;> cases s'
  · simp
  · exact he
  · simpa only [neg_sub,neg_zero] using he.neg
  simp

theorem Approx.diff (h : Approx (table W)) (hp : Periodic W) (hw : SpinForm W)
    (s t p q : Bool) :
    Tendsto (fun x => table W s t x - table W p q x) cofinite (𝓝 0) := by
  have hn : Tendsto (fun x : Pt => -x) cofinite cofinite :=
    (show Function.Injective (fun x : Pt => -x) from neg_injective).tendsto_cofinite
  have hr : Tendsto (fun x => table W p t x - table W p q x) cofinite (𝓝 0) := by
    simp_rw [hp.flip hw p t,hp.flip hw p q]
    exact (h.first t q p).comp hn
  simpa only [sub_add_sub_cancel,zero_add] using (h.first s p t).add hr

theorem Approx.all_pairs (h : Approx (table W)) (hp : Periodic W) (hw : SpinForm W)
    {b : ℝ} (hb : Tendsto (honeyCell W) cofinite (𝓝 b)) (s t : Bool) :
    Tendsto (table W s t) cofinite (𝓝 b) := by
  have hx := h.diff hp hw s t
  have hr (p : Bool) := ((hx p false).add (hx p true)).div_const 2
  have hh := (((hr false).add (hr true)).div_const 2).add hb
  rw [cell_mix] at hh
  norm_num only [zero_add,zero_div] at hh
  exact hh.congr' (Eventually.of_forall fun x => by dsimp only [mix]; ring)

end Plane

end Kondo
