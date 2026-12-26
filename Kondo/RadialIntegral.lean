module

public import Kondo.RadialSeries
public import Kondo.RevIntegral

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


open MeasureTheory Set
variable {h s : ℝ}

def pref (h : ℝ) := π/(2*level h*√(level h))
def coeff (h : ℝ) (n : ℕ) := (n+1:ℝ) * wall (n+1) * rate h^n

theorem level_pos (hh : 0 ≤ h) : 0 < level h := lt_of_lt_of_le (by norm_num) (level_le hh)

theorem pref_pos (hh : 0 ≤ h) : 0 < pref h := by
  have hw := level_pos hh
  unfold pref
  positivity

theorem scaled (hh : 0 ≤ h) (n : ℕ) (s : ℝ) :
    weight h n s =
    ((n+1:ℝ)*9*rate h^n/level h^2) * Reverse.w (n+1) (3/√(level h)*s) := by
  have hp := level_pos hh
  have hw := width_pos hh s
  have he : (3/√(level h)*s)^2+9 = 9*width h s/level h := by
    rw [mul_pow,div_pow,sq_sqrt hp.le,width]
    field_simp
    ring
  have hb : rate h * (9/(9*width h s/level h)) = speed h/width h s := by
    rw [rate,speed]
    field_simp
    unfold level
    ring
  rw [weight,Reverse.w,Reverse.base,he,pow_succ _ n,← hb,mul_pow]
  field_simp

theorem weight_integral (hh : 0 ≤ h) (n : ℕ) :
    (∫ s in Ioi 0, weight h n s) = pref h * coeff h n := by
  have hp := level_pos hh
  have hy : 0 < 3/√(level h) := by positivity
  simp only [scaled hh]
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hy,mul_zero,w_integral,smul_eq_mul,
    pref,coeff]
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem weight_int (hh : 0 ≤ h) (n : ℕ) : IntegrableOn (weight h n) (Ioi 0) := by
  have hr := rate_pos h
  have hw := wall_pos (n+1)
  have hp := pref_pos hh
  by_contra hn
  have he := weight_integral hh n
  rw [integral_undef hn,coeff] at he
  exact (ne_of_lt (by positivity)) he

theorem weight_cap (hh : 0 ≤ h) (n : ℕ) (s : ℝ) :
    weight h n s ≤ (n+1:ℝ)*rate h^n/level h^2 := by
  have hw := level_pos hh
  have ha : level h ≤ width h s := by unfold width; nlinarith
  have hs : 0 ≤ speed h := by unfold speed; positivity
  have hb : speed h / level h = rate h := by
    unfold speed level rate
    field_simp
  rw [weight,← hb]
  gcongr
  exact div_nonneg hs (width_pos hh s).le

end Radial

end Kondo
