module

public import Kondo.RadialUse
public import Kondo.BlochSelect

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {B k R r F X C t D d l : ℝ}

theorem Fit.price (h : Fit B k R r F X C) (ht : 1/20000 ≤ t) (hl : t ≤ B)
    (hd : 0 < D) (hu : D ≤ 0.1342) {a : ℝ} (ha : 0 < a)
    (he : 0.996*pref (k*t)*((R/t)*a*(F*t^2)) ≤ π*(2*l*a)) : C*t ≤ l/D := by
  have ht' : 0 < t := by linarith
  have hk : 0 < k := by linarith [h.coef]
  have hy := level_pos (by positivity : 0 ≤ k*t)
  have hh := h.size_bound ht'.le hl
  have hc : 4*(level (k*t)*√(level (k*t)))*D*C ≤ 0.996*R*F := by
    have hp := h.slope
    have hx := h.Xpos
    refine le_trans ?_ h.cost
    gcongr
  rw [pref] at he
  have hz : 0 < π := pi_pos
  field_simp at he
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < level (k*t)*√(level (k*t)) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hc ht'.le]

open Diffusion
variable {L : ℕ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

theorem Fit.eigen (h : Fit B k R r F X C) (ht : 1/20000 ≤ t) (hl : t ≤ B)
    (hd : 0 < d) (hd' : d ≤ 1/80000000) (hv : 400000000000 < L+3)
    (hD : 0 < D) (hD' : D ≤ 0.1342) {A : ℝ} (hr : Regular (freeK (honeyJ L) d) A)
    (he : Joint.Bands (freeK (honeyJ L) d) (Trinomial.walk L) U e τ)
    (i : Honey L) (ht' : 1-τ i=t^2) : C*t ≤ e i/D := by
  obtain ⟨j,a,ha,hj,hp⟩ := Bloch.select hr (free_invariant L hd) he i
  apply h.price ht hl hD hD' ha
  rw [← hp]
  exact h.projection ht hl hd hd' hv j (by linarith) a

end Radial

end Kondo
