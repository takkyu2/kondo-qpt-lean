module

public import Kondo.ModeTotal
public import Kondo.HoneyRead

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem honey_modes (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      Readout.Modal (freeK (honeyJ L) (g/20)) honeyColor ω
        (Fintype.card (Honey L) * (0.05328 * exchangeErrorScale g + ε)) := by
  obtain ⟨N,hN⟩ := honey_readout g hg ht ε hε
  refine ⟨N,fun L hL ω hw => ?_⟩
  exact Readout.modal (honey_shell L) (honey_finite L g 0 hg le_rfl) hw
    (ordering_injective _) (honey_bip L).1 (by positivity)
    fun F G => (hN L hL _ F G).1 ω hw

theorem cube_modes (m : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    ∀ ω, Ground (H (ordering _) (cubeJ m) g 0) ω →
      Readout.Modal (freeK (cubeJ m) (g/20)) cubeColor ω
        (0.05328 * Fintype.card (Cube m) * exchangeErrorScale g) := by
  intro ω hw
  exact Readout.modal (cube_shell m) (cube_finite m g 0 hg le_rfl) hw
    (ordering_injective _) (cube_bip m).1 (by positivity)
    fun F G => (cube_readout m g hg ht F G).1 ω hw

end Kondo
