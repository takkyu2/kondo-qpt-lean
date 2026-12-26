module

public import Kondo.GapFunc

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

theorem scaled_arsinh (hs : 0 < s) (hs' : s ≤ 1)
    (hx : 0 ≤ x) {a : ℝ} (ha : 0 < a) (hc : x + √(1+x^2) ≤ a) :
    arsinh (x / s) ≤ log s⁻¹ + log a := by
  rw [arsinh,← Real.log_mul (by positivity) ha.ne']
  apply log_le_log (by positivity)
  have he : √(1+(x/s)^2) = √(s^2+x^2)/s := by
    rw [show 1+(x/s)^2 = (s^2+x^2)/s^2 by field_simp,Real.sqrt_div (by positivity),
      Real.sqrt_sq hs.le]
  rw [he,← add_div,inv_mul_eq_div,div_le_div_iff_of_pos_right hs]
  exact le_trans (add_le_add_right (Real.sqrt_le_sqrt (by nlinarith)) x) hc

theorem both_arsinh (hs : 0 < s) (hs' : s ≤ 1) :
    arsinh (1/(0.399*s)) + arsinh ((1/2)/(0.399*s)) ≤ 2*log s⁻¹ + 2.8 := by
  have h1 : 1/0.399 + √(1+(1/0.399)^2) ≤ (16:ℝ)/3 := by
    rw [← le_sub_iff_add_le',sqrt_le_iff]
    norm_num
  have h2 : (1/2)/0.399 + √(1+((1/2)/0.399)^2) ≤ (3:ℝ) := by
    rw [← le_sub_iff_add_le',sqrt_le_iff]
    norm_num
  have h3 := scaled_arsinh hs hs' (by norm_num) (by norm_num) h1
  have h4 := scaled_arsinh hs hs' (by norm_num) (by norm_num) h2
  have h5 : log ((16:ℝ)/3) + log 3 = 4 * log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),show (16:ℝ)/3*3 = 2^4 by norm_num,
      Real.log_pow,Nat.cast_ofNat]
  rw [show (1:ℝ)/(0.399*s) = (1/0.399)/s by ring,
    show ((1:ℝ)/2)/(0.399*s) = ((1/2)/0.399)/s by ring]
  linarith [log_two_lt_d9]

end DOS

end Kondo
