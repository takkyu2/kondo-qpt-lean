module

public import Kondo.HoneyBend
public import Kondo.MeasPhys

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem honey_readout (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ (D : Type) [Fintype D] (F G : D → Honey L → ℝ),
      let A := H (ordering _) (honeyJ L) g 0
      let K := freeK (honeyJ L) (g/20)
      let test := fun (ω : Op (Honey L) →ₗ[ℝ] ℝ) =>
        ω (Readout.gain K honeyColor F G) - Readout.damage F K honeyColor ω -
          ∑ k, Readout.fee K (G k)
      (∀ ω, Ground A ω → test ω ≤
        Fintype.card (Honey L) * (0.05328*exchangeErrorScale g + ε)) ∧
      ∀ T : ℝ, 0 < T → ∀ c : Bool, test (gibbs A T c) ≤
        Fintype.card (Honey L) * (0.05328*exchangeErrorScale g + ε + T/g^2 * Real.log 8) := by
  obtain ⟨N,hN⟩ := honey_gaussian (g/20) ε (by positivity) hε
  obtain ⟨M,hM⟩ := exists_nat_gt (80000/g)
  refine ⟨max N M,?_⟩
  intro L hL D _ F G
  have hv : 80000 ≤ ((L:ℝ)+3)*g := by
    have hm : (M:ℝ) ≤ L := by exact_mod_cast (le_max_right N M).trans hL
    rw [← div_le_iff₀ hg]
    linarith
  have h := honey_rkky L g hg ht hv
  have he := hN L ((le_max_left _ _).trans hL)
  dsimp only
  constructor
  · intro ω hw
    have hi := ground_rotation (ordering_injective _) honey_symm (honey_bip L)
      honey_connected hg le_rfl hw
    have hm := Readout.bound (DOS.kernel_symmetric honey_symm _) hw.1.1 hi F G he
    linarith only [hm,(h.2.1 ω hw).1]
  intro T hT c
  have hs := (gibbs_bound _ _ _ g 0 T (ordering_injective _) honey_symm (honey_bip L)
    honey_connected hg le_rfl hT c).2.1
  have hm := Readout.bound (DOS.kernel_symmetric honey_symm _) hs
    (thermal_rotation _ _ _ _ _ _) F G he
  have ha := h.2.2 T hT c
  rw [Nat.cast_ofNat] at ha
  linarith only [hm,ha]

end Kondo
