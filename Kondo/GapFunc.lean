module

public import Kondo.AngleTight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

open Real

variable {d x : ℝ}

def profile (s d : ℝ) := 0.285/√(d^2 + (0.399*s)^2)

theorem profile_pos (hs : 0 < s) (d : ℝ) : 0 < profile s d := by
  unfold profile
  positivity

theorem profile_zero (hs : 0 < s) : profile s 0 ≤ 1/s := by
  rw [profile,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,sqrt_sq (by positivity),
    div_le_div_iff₀ (by positivity) hs]
  linarith

theorem profile_mono (hs : 0 < s) (hd : 0 ≤ d) (h : d ≤ x) :
    profile s x ≤ profile s d :=
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (sqrt_le_sqrt (by gcongr))

theorem gapD_bound (hs : 0 < s) (r : ℝ) :
    (r^2-1)^2+(1.4*s)^2 ≤ gapD s r ^ 2 := by
  rw [gapD_sq hs]
  linarith only [sq_nonneg (s^2),sq_nonneg (s*r),sq_nonneg s]

theorem profile_bound {a : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (hd : 0 ≤ d)
    (hx : d ≤ |r^2-1| * (0.285+a*d)) :
    1/gapD s r ≤ profile s d + a := by
  let X := √(d^2+(0.399*s)^2)
  have hp : 0 < X := by unfold X; positivity
  have hu : d ≤ X := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have h1 : d ≤ |r^2-1| * (0.285+a*X) := hx.trans
    (mul_le_mul_of_nonneg_left (by gcongr) (abs_nonneg _))
  have h2 : 0.399*s ≤ (1.4*s)*(0.285+a*X) := by
    linarith [mul_nonneg hs.le (mul_nonneg ha hp.le)]
  have h3 : X ≤ (0.285+a*X)*gapD s r := by
    have ht := gapD_pos hs r
    apply le_of_sq_le_sq _ (by positivity)
    have he : X^2 = d^2+(0.399*s)^2 := sq_sqrt (by positivity)
    rw [he,mul_pow]
    have h4 := pow_le_pow_left₀ hd h1 2
    rw [mul_pow,sq_abs] at h4
    have h5 := pow_le_pow_left₀ (by positivity) h2 2
    linarith only [h4,h5,mul_le_mul_of_nonneg_left (gapD_bound hs r)
      (sq_nonneg (0.285+a*X))]
  change 1/gapD s r ≤ 0.285/X + a
  rw [show 0.285/X+a = (0.285+a*X)/X by field_simp,div_le_div_iff₀ (gapD_pos hs r) hp]
  linarith

end DOS

end Kondo
