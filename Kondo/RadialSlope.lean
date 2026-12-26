module

public import Kondo.RadialBound
public import Kondo.RadialIntegral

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


structure Fit (b k R r F X C : ℝ) : Prop where
  coef : 1 ≤ k
  pos : 0 < R
  ratio : 0 < r
  fac : 0 < F
  Xpos : 0 < X
  slope : 0 ≤ C
  small : k*b ≤ 0.3
  short : 13.5*b^2 < 4
  scat : 9 ≤ 2*k^2*(4-13.5*b^2)
  lower : R*k ≤ 2.46*(2.98-2.71*(k*b))
  maxRatio : r*b ≤ 1
  mean : R*r ≤ 1.44
  det : 2*(3*r+2*k^2*b/3)*F ≤ 9*r
  size : ((1+k*b/2)*(9+(k*b)^2))^3 ≤ X^2
  cost : 4*X*0.1342*C ≤ 0.996*R*F

variable {B k R r F X C t : ℝ}

theorem Fit.scatter (h : Fit B k R r F X C) (ht : 0 ≤ t) (hl : t ≤ B)
    {S : ℝ} (hs : 0 ≤ S) (hs' : S ≤ 3/2*(9*t^2)) (hv : S*(4-S) ≤ 9*t^2) :
    S ≤ 2*(k*t)^2 := by
  have ha : S ≤ 13.5*B^2 := by nlinarith [pow_le_pow_left₀ ht hl 2]
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h.short)
  nlinarith only [mul_le_mul_of_nonneg_left ha hs,hv,mul_le_mul_of_nonneg_right h.scat (sq_nonneg t)]

theorem Fit.determinant (h : Fit B k R r F X C) (ht : 0 ≤ t) (hl : t ≤ B)
    {S : ℝ} (hs : S ≤ 2*(k*t)^2) :
    2*(3*(r*t)+S/3)*(F*t^2) ≤ (r*t)*(9*t^2) := by
  have hf := h.fac
  have hx : S ≤ 2*k^2*B*t := by
    nlinarith only [hs,mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*k^2*t)]
  linarith only [mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ F*t^2),
    mul_le_mul_of_nonneg_right h.det (by positivity : 0 ≤ t^3)]

theorem Fit.size_bound (h : Fit B k R r F X C) (ht : 0 ≤ t) (hl : t ≤ B) :
    level (k*t) * √(level (k*t)) ≤ X := by
  have hk : 0 < k := by linarith [h.coef]
  have hb := ht.trans hl
  have hr := level_pos (by positivity : 0 ≤ k*t)
  have hc : level (k*t)^3 ≤ X^2 := by
    refine le_trans ?_ h.size
    unfold level
    gcongr
  have hy := sq_sqrt hr.le
  nlinarith only [hc,h.Xpos,congrArg (fun x => level (k*t)^2*x) hy]

end Radial

end Kondo
