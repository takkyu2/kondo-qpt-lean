module

public import Kondo.PairBulk

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem honey_distance (g : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (W : Bool × ℤ × ℤ → Bool × ℤ × ℤ → ℝ)
    (hW : SpinLimit Honey honeyMod (fun L => H (ordering _) (honeyJ L) g 0) W) :
    ∃ b, 0 ≤ b ∧ b ≤ 1/4 ∧ Tendsto (fun R => smear R (honeyCell W) 0) atTop (𝓝 b) ∧
      (∀ i, Tendsto (fun j => honeySign i * honeySign j * W i j) cofinite (𝓝 b)) ∧
      ∀ a : ℝ, 0 < a → a ≤ 1/512 → ∀ R : ℕ, 0 < R →
        0 ≤ smear R (honeyCell W) 0 - b ∧
        smear R (honeyCell W) 0 - b ≤ 8*Real.sqrt (645120/a^3)/R + 1210500*a := by
  obtain ⟨b,hb,hu,hm,hd,h⟩ := (Pairing.approx hg hg' hW).transfer
    (((honey_bulk g 0 hg le_rfl).2 W hW).2.2) hW.form
  refine ⟨b,hb,hu,hm,hd,fun a ha hl R hr => ?_⟩
  have ht := h _ _ (Pairing.bulk hg hg' ha hl hW) R hr
  rw [Pairing.amp,show 2*(605250*a) = 1210500*a by ring] at ht
  exact ht

end Kondo
