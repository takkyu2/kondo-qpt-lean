module

public import Kondo.ReefUnit
public import Kondo.ReefRestrict

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis Diffusion
variable {L : ℕ} {d : ℝ}

theorem energy_min (hd : Size L d) (k : Point L) (v : Bool → ℂ) :
    2*unitFee L d*aim (complement k)*Bloch.mass v ≤ energy (freeK (honeyJ L) d) v k := by
  have a := upper_min hd k (v true)
  have b := upper_min hd k (v false)
  rw [same_exact] at a b
  have hh := (Radial.parameters hd).2.2.2.2.2.1
  have hp : 0 ≤ unitFee L d := by unfold unitFee; linarith only [hh]
  have c := (mul_le_mul_of_nonneg_left (across_floor k (v true) (v false)) hp).trans
    (lower_min hd k (v true) (v false))
  rw [split_rows hd,Bloch.mass]
  linarith only [a,b,c]

theorem dispersion (hd : Size L d) {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}
    (he : Joint.Bands (freeK (honeyJ L) d) (Trinomial.walk L) U e τ) (i : Honey L) :
    (1.28-0.73*(1-τ i))*(1-τ i) ≤ e i / Infra.count (freeK (honeyJ L) d) := by
  obtain ⟨hr,_,_,_,_,hD,_⟩ := Radial.parameters hd
  obtain ⟨k,v,hv,hk,hh⟩ := Bloch.select hr (free_invariant L hd.pos) he i
  have h := energy_min hd k v
  rw [hh,complement,hk,show 9*τ i/9=τ i by ring,unitFee,aim] at h
  rw [le_div_iff₀ (by linarith only [hD] : 0 < Infra.count (freeK (honeyJ L) d))]
  apply le_of_mul_le_mul_right _ hv
  linarith only [h]

end Reef

end Kondo
