module

public import Kondo.GridMoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

theorem cost_eq (t n : ℕ) :
    (cost n t : ℝ) / (unit:ℝ)^n - 1 = ((t:ℝ)/unit - 1)^n := by
  have hu := unit_pos
  rw [show (t:ℝ)/unit - 1 = (t-unit:ℝ)/unit by field_simp,div_pow,cost]
  split
  · next ht =>
    rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub ht]
    field_simp
    ring
  next ht =>
    have h := le_of_not_ge ht
    rw [show (t-unit:ℝ) = -((unit:ℝ)-t) by ring]
    split
    · next he =>
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow,Nat.cast_sub h,
        Even.neg_pow (Nat.even_iff.mpr he)]
      field_simp
      ring
    · next he =>
      rw [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le unit t) n),Nat.cast_pow,Nat.cast_pow,
        Nat.cast_sub h,Odd.neg_pow (Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he))]
      field_simp
      ring

theorem cost_bound (i j l n : ℕ) :
    profile (point i j l)^n ≤
      (cost n (code i j l) : ℝ)/(unit:ℝ)^n - 1 + n*(3/10^7:ℝ) := by
  rw [cost_eq]
  exact (sub_le_iff_le_add'.mp (by
    rw [← neg_sub]
    exact neg_le_abs _ |>.trans (uniform_pow i j l n)))

theorem short_bound (hx : |x| ≤ 1) : short x ≤ 80.5 := by
  have hh (i : ℕ) : x^i ≤ 1 := le_of_abs_le (by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hx)
  have hs := sum_le_sum (s:=range 80) (fun i _ => hh i)
  norm_num at hs
  unfold short
  linarith only [hs,hh 80]

theorem short_inv (hx : |x| ≤ 1) (he : x ≠ 1) : short x ≤ (1-x)⁻¹ := by
  have hn := (abs_le.mp hx).1
  have hp := (abs_le.mp hx).2
  have ht := geom_sum_mul x 80
  have hs : 0 < 1-x := sub_pos.mpr (lt_of_le_of_ne hp he)
  rw [short,← one_div,le_div_iff₀ hs]
  linarith only [ht,mul_nonneg (show 0 ≤ x^80 by positivity) (show 0 ≤ 1+x by linarith)]

end Grid

end Kondo
