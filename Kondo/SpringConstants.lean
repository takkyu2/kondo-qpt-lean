module

public import Kondo.SpringFees
public import Kondo.SpringDouble

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


variable {t D l A : ℝ}

def slope (t : ℝ) := (0.69-0.29*t)/(1+t)
def reserve (t : ℝ) := 6.73-2.79*t

theorem mass_bound (ht : 0 ≤ t) (hl : t ≤ 0.4) :
    0 < reserve t ∧ 0 ≤ slope t := by
  unfold reserve slope
  exact ⟨by linarith,div_nonneg (by linarith) (by positivity)⟩

theorem extent (ht : 0 ≤ t) (hl : t ≤ 0.4) :
    Radial.level (1.088*t)*√(Radial.level (1.088*t)) ≤ 27*(1+t) := by
  have hh : Radial.level (1.088*t) ≤ 9+5.5*t := by
    unfold Radial.level
    linarith only [ht,mul_le_mul_of_nonneg_left hl ht,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]
  have hp := Radial.level_pos (by positivity : 0 ≤ 1.088*t)
  have he : (9+5.5*t)^3 ≤ (27*(1+t))^2 := by
    linarith only [ht,mul_le_mul_of_nonneg_left hl ht,mul_le_mul_of_nonneg_left hl (sq_nonneg t)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hp.le,← pow_succ]
  exact (pow_le_pow_left₀ hp.le hh 3).trans he

theorem charge (ht : 1/20000 ≤ t) (hl : t ≤ 0.4)
    (hd : 0 < D) (hu : D ≤ 0.1342) (ha : 0 < A)
    (he : 0.996*pref (1.088*t)*((reserve t/t)*A*(1.5*t^2)) ≤ π*(2*l*A)) :
    slope t*t ≤ l/D := by
  have ht' : 0 < t := by linarith
  have hy := Radial.level_pos (by positivity : 0 ≤ 1.088*t)
  have hh := extent ht'.le hl
  have hc : 4*(Radial.level (1.088*t)*√(Radial.level (1.088*t)))*D*slope t ≤ 0.996*reserve t*1.5 := by
    have hp := (mass_bound ht'.le hl).2
    have hu' : 4*(27*(1+t))*0.1342*slope t ≤ 0.996*reserve t*1.5 := by
      unfold slope reserve
      field_simp
      linarith
    exact le_trans (by gcongr) hu'
  rw [pref] at he
  have hz : 0 < π := pi_pos
  field_simp at he
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show 0 < Radial.level (1.088*t)*√(Radial.level (1.088*t)) by positivity)
  linarith only [he,mul_le_mul_of_nonneg_right hc ht'.le]

end Spring

end Kondo
