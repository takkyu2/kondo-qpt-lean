module

public import Kondo.BlochPick
public import Kondo.BlochRight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

variable {K : Honey L → Honey L → ℝ} {v : Bool → ℂ} {k : Point L}

theorem pick_rate {w : Honey L → ℝ} (he : (Trinomial.walk L)^2 *ᵥ w = r • w)
    (hp : 0 < mass (lift w k)) : ‖honeyF k‖^2 = 9*r := by
  have hh : ∃ p, lift w k p ≠ 0 := by
    by_contra! ha
    simp [mass,ha] at hp
  obtain ⟨p,hp⟩ := hh
  have ht := mul_right_cancel₀ hp (square_eigen he k p)
  exact_mod_cast ht

theorem select (hk : Regular K r) (ht : Diffusion.Invariant (Matrix.of K))
    {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}
    (he : Joint.Bands K (Trinomial.walk L) U e τ) (i : Honey L) :
    ∃ (k : Point L) (v : Bool → ℂ), 0 < mass v ∧ ‖honeyF k‖^2 = 9*τ i ∧
      energy K v k = 2*e i*mass v := by
  have hn : U i ≠ 0 := by
    intro hh
    have hr := he.1.1 i i
    simp [hh] at hr
  obtain ⟨k,h⟩ := choose hn
  exact ⟨k,lift (U i) k,h,pick_rate (he.2 i) h,
    projection hk ht (Joint.free_action hk he.1 i) k⟩

theorem free_invariant (L : ℕ) (hd : 0 < d) :
    Diffusion.Invariant (Matrix.of (freeK (honeyJ L) d)) := by
  simpa only [Diffusion.normal,inv_one,one_smul] using translate_free (L := L) (c := 1) hd

end Bloch

end Kondo
