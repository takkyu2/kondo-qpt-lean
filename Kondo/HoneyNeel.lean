module

public import Kondo.NeelFinite
public import Kondo.ModeFinal
public import Kondo.HoneyDistance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo


/-- Fixed positive exchange, followed by the thermodynamic limit and then infinite distance. -/
theorem honey_neel (g : ℝ) (hg : 0 < g) (hl : g ≤ 1/2^22) :
    (∃ W, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) ∧
    ∀ W, SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W →
    ∃ b, 0.0026 ≤ b ∧ b ≤ 1/4 ∧
      ∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b) := by
  refine ⟨spin_limit_exists _ _,?_⟩
  intro W hW
  obtain ⟨b,hb,hb',_,hw,_⟩ := honey_distance g hg (by linarith) W hW
  refine ⟨b,?_,hb',hw⟩
  obtain ⟨ρ,φ,hρ,hφ,hy⟩ := hW
  have h1 := Diffusion.large hg hl (by norm_num : (0:ℝ)<1/256) le_rfl
    (by decide : 1 < (54000:ℕ)) hb (by norm_num : (0:ℝ)<1/10000000000)
    hφ hρ hy (hw Diffusion.origin)
  have h2 := hφ.tendsto_atTop.eventually (Reverse.eventually_size
    (show 0 < g/20 by positivity) (by linarith : g/20 ≤ 1/80000000))
  obtain ⟨M,hM⟩ := honey_modes g hg hl (1/10000000000) (by norm_num)
  obtain ⟨n,hh,hs,hm⟩ := (h1.and (h2.and
    (hφ.tendsto_atTop.eventually (eventually_ge_atTop M)))).exists
  exact Neel.finite hg hl hs (hρ _) (hM _ hm _ (hρ _)) hh

end Kondo
