module

public import Kondo.ShoalLoad
public import Kondo.WalkPacket

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Shoal

open Real DOS Readout Diffusion Trinomial

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {T B : Matrix V V ℝ}
  {e τ f η : V → ℝ} {ω : Op V →ₗ[ℝ] ℝ} {b c a h d D C L' : ℝ}
  {L n m : ℕ}

variable [DecidableEq V] {J : V → V → ℝ}

theorem sign (hg : Graph J η T) (n : ℕ) (i j : V) :
    -(η i*η j)*(T^(2*n)) i j ≤ 0 := by
  by_cases hz : (T^(2*n)) i j = 0
  · simp [hz]
  have ha := hg.parity (2*n) (i := j) (j := i) hz
  rw [pow_mul,neg_one_sq,one_pow,one_mul] at ha
  rw [ha,hg.sign,neg_one_mul]
  exact neg_nonpos.mpr (hg.positive _ j i)

theorem even_trace (hg : Graph J η T) (he : Joint.Bands K T U e τ)
    (hs : ∀ i j, K i j = K j i)
    (hz : ∀ i j, 0 ≤ K i j*(η i*η j*zz ω i j)) (n : ℕ)
    (hb : ∀ i, (T^(2*n)) i i ≤ b) :
    (∑ k, τ k^n * Readout.load K η ω (U k)) ≤ 2*b*offMoment K η ω := by
  simpa only [add_zero] using weighted he.1 (Joint.power he n) hg.sign hs hz hb (sign hg n)

end Shoal

end Kondo
