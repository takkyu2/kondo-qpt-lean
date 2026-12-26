module

public import Kondo.MeasureLaw
public import Kondo.RKEstimate

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem cube_readout {D : Type} [Fintype D] (m : ℕ) (g : ℝ)
    (hg : 0 < g) (ht : g ≤ 1/2^22) (F G : D → Cube m → ℝ) :
    let A := H (ordering _) (cubeJ m) g 0
    let K := freeK (cubeJ m) (g/20)
    let test := fun (ω : Op (Cube m) →ₗ[ℝ] ℝ) =>
      ω (Readout.gain K cubeColor F G) - Readout.damage F K cubeColor ω -
        ∑ k, Readout.fee K (G k)
    (∀ ω, Ground A ω → test ω ≤ 0.05328 * Fintype.card (Cube m) * exchangeErrorScale g) ∧
    ∀ T : ℝ, 0 < T → ∀ c : Bool, test (gibbs A T c) ≤
      Fintype.card (Cube m) * (0.05328*exchangeErrorScale g + T/g^2 * Real.log 8) := by
  have h := cube_rkky m g hg ht
  have hd : 0 < g/20 := by positivity
  dsimp only
  constructor
  · intro ω hw
    have hi := ground_rotation (ordering_injective _) cube_symm (cube_bip m)
      cube_connected hg le_rfl hw
    have hm := cube_measurement m _ hd ω hw.1.1 hi F G
    dsimp only at hm
    linarith only [hm,(h.2.1 ω hw).1]
  intro T hT c
  have hs := (gibbs_bound _ _ _ g 0 T (ordering_injective _) cube_symm (cube_bip m)
    cube_connected hg le_rfl hT c).2.1
  have hm := cube_measurement m _ hd _ hs (thermal_rotation _ _ _ _ _ _) F G
  have he := h.2.2 T hT c
  dsimp only at hm
  rw [Nat.cast_ofNat] at he
  linarith only [hm,he]

end Kondo
