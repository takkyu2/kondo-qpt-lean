module

public import Kondo.AbsMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

namespace Path

variable {D : Op V}

/-- The electronic reference, the exchange operator, and the localized-spin interaction. -/
def parabola (A B D : Op V) (r t : ℝ) := A + t • B + (r - t^2) • D

omit [Fintype V] in
theorem formula (A B D : Op V) (r t : ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    ω (parabola A B D r t) = ω A + t * ω B + (r - t^2) * ω D := by
  simp only [parabola,map_add,map_smul,smul_eq_mul]

omit [Fintype V] in
theorem contact_test (A B D : Op V) (r t : ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    HasDerivAt (fun s => ω (parabola A B D r s)) (ω B - 2*t*ω D) t := by
  simp_rw [formula]
  convert ((hasDerivAt_const t (ω A)).add ((hasDerivAt_id' t).mul_const (ω B))).add
    (((hasDerivAt_const t r).sub ((hasDerivAt_id' t).pow 2)).mul_const (ω D)) using 1
  norm_num
  ring

theorem graph_min {X : Type} [TopologicalSpace X] (S : Set X)
    (hs : IsCompact S) (hn : S.Nonempty) (hab : a ≤ b)
    (E : ℝ → ℝ) (F : ℝ × X → ℝ) (hf : Continuous F)
    (he : ∀ t, ∀ x ∈ S, E t ≤ F (t,x))
    (hu : ∀ t, ∃ x ∈ S, E t = F (t,x)) : Attain E a b := by
  intro p hp
  have hc : Continuous (fun x : ℝ × X => F x - p x.1) := hf.sub (hp.comp continuous_fst)
  obtain ⟨⟨x,w⟩,hx,hm⟩ := (isCompact_Icc.prod hs).exists_isMinOn
    ((Set.nonempty_Icc.mpr hab).prod hn) hc.continuousOn
  refine ⟨x,hx.1,?_⟩
  intro t ht
  obtain ⟨v,hv,hw⟩ := hu t
  have h : F (x,w) - p x ≤ F (t,v) - p t :=
    hm (show (t,v) ∈ Set.Icc a b ×ˢ S from ⟨ht,hv⟩)
  rw [← hw] at h
  exact (sub_le_sub (he x w hx.2) (le_refl (p x))).trans h

theorem achieved (A B D : Op V) (r : ℝ) (hab : a ≤ b) :
    Attain (fun t => minEnergy (parabola A B D r t)) a b := by
  refine graph_min (stateBox V) (stateBox_compact V) (stateBox_nonempty V) hab _
    (fun x => density x.2 (parabola A B D r x.1)) ?_ ?_ ?_
  · have hd (Y : Op V) : Continuous fun x : ℝ × Entries V => density x.2 Y :=
      (continuous_density Y).comp continuous_snd
    simp only [formula]
    exact ((hd A).add (continuous_fst.mul (hd B))).add
      ((continuous_const.sub (continuous_fst.pow 2)).mul (hd D))
  · intro t w hw
    exact minEnergy_le _ (ω := density w) hw.2
  intro t
  obtain ⟨σ,hσ,h0⟩ := minEnergy_exists (parabola A B D r t)
  exact ⟨coords σ,hσ.in_box,by simp only [density_coords,h0]⟩

end Path

end Kondo
