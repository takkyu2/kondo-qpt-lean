module

public import Kondo.RadialSlope
public import Kondo.RadialSpread
public import Kondo.RadialPay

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


variable {B k R r F X C t : ℝ}

theorem Fit.buy (h : Fit B k R r F X C) (ht : 1/20000 ≤ t) (hl : t ≤ B)
    (hm : 400000000000 ≤ m) (hv : m < N) :
    R/t ≤ spreadFee N m (k*t) ∧ R/t*(r*t) ≤ meanFee N m (k*t) := by
  have hk : 0 < k := by linarith [h.coef]
  have ht' : 0 < t := by linarith
  have hh : 1/20000 ≤ k*t := by nlinarith [h.coef]
  have hb := (mul_le_mul_of_nonneg_left hl hk.le).trans h.small
  have hw : 161 < N := by omega
  constructor
  · apply (div_le_iff₀ ht').mpr
    apply le_of_mul_le_mul_right _ hk
    have hf := spread_bound hv hw hm hh
    linarith only [hf,h.lower,mul_le_mul_of_nonneg_left hl hk.le]
  rw [show R/t*(r*t)=R*r by field_simp]
  exact h.mean.trans (mean_bound hw (by omega) (by positivity) hb)

open Diffusion
variable {L : ℕ} {d : ℝ}

theorem Fit.projection (h : Fit B k R r F X C) (ht : 1/20000 ≤ t) (hl : t ≤ B)
    (hd : 0 < d) (hd' : d ≤ 1/80000000) (hv : 400000000000 < L+3)
    (j : Point L) (he : 9-‖honeyF j‖^2=9*t^2) (a : Bool → ℂ) :
    0.996*pref (k*t)*((R/t)*Bloch.mass a*(F*t^2)) ≤ π*energy (freeK (honeyJ L) d) a j := by
  obtain ⟨u,v,hu,hv',hx,hy,hb,hs⟩ := pick j
  rw [he] at hb hs
  have hk : 0 < k := by linarith [h.coef]
  have ht' : 0 < t := by linarith
  have ha := h.scatter ht'.le hl (scatter_nn 1 u v) hb hs
  have hi := h.buy ht hl (le_refl _) hv
  have hr := h.ratio
  have hf := h.fac
  have hp := h.pos
  refine pay hu hv' hx hy (by positivity) ha hd hd' hv le_rfl a (w := r*t) (by positivity)
    ((mul_le_mul_of_nonneg_left hl hr.le).trans h.maxRatio) (by positivity) ?_
    (by positivity) hi.1 hi.2
  rw [hx,hy]
  change _ ≤ r*t*(9-‖honeyF j‖^2)
  rw [he]
  exact h.determinant ht'.le hl ha

end Radial

end Kondo
