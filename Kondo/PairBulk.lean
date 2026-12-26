module

public import Kondo.PairPass
public import Kondo.PairClose

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

variable {W : Site → Site → ℝ}

theorem bulk (hg : 0 < g) (hg' : g ≤ 1) (ha : 0 < a) (hl : a ≤ 1/512)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    CanTest (table W) (605250*a) (amp a) := by
  obtain ⟨ω,φ,hw,hφ,h⟩ := hW
  let X := fun n => record (φ n) g a (ω (φ n))
  have hc : ∀ᶠ n in atTop, ∀ s t x, |X n s t x| ≤ 605250*a+1/4 := by
    filter_upwards [hφ.tendsto_atTop.eventually
      (late hg hg' ha hl (show 0 < (1:ℝ) by norm_num) (show 0 < (1:ℝ) by norm_num))]
      with n hn
    exact endpoint_cap (hw (φ n)).1.1 (hn _ (hw (φ n))).1
  obtain ⟨B,ψ,hψ,hz⟩ := extract X _ hc
  have ht := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  exact ⟨B,pass hg hg' ha hl hw ht hz,close hg hg' ha hl hw ht
    (fun i j => (h i j).comp hψ.tendsto_atTop) hz⟩

theorem common (he : 0 < ε) :
    ∃ K, ∀ (g : ℝ) (_ : 0 < g) (_ : g ≤ 1) (W : Site → Site → ℝ),
      SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W →
        CanTest (table W) ε K := by
  let a := min (1/512:ℝ) (ε/605250)
  have h : 0 < a := by unfold a; positivity
  have ht : 605250*a ≤ ε := by
    have : a ≤ ε/605250 := min_le_right _ _
    linarith
  refine ⟨amp a,fun g hg hg' W hW => ?_⟩
  obtain ⟨B,hb,hc⟩ := bulk hg hg' h (min_le_left _ _) hW
  exact ⟨B,hb,fun s t x => (hc s t x).trans ht⟩

theorem approx (hg : 0 < g) (hg' : g ≤ 1)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    Approx (table W) := by
  intro ε he
  obtain ⟨K,h⟩ := common he
  exact ⟨K,h g hg hg' W hW⟩

end Pairing

end Kondo
