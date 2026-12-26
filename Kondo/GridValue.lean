module

public import Kondo.GridConversion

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

theorem money_le (t : ℕ) (hx : |x| ≤ 1) (hm : (t:ℝ)/unit - 1 - x ≥ -(3/10^7:ℝ)) :
    short x ≤ money t / (10^6:ℝ) := by
  let b := 19999997*unit-10^7*t
  change short x ≤ ((if b=0 then 80500000 else 10^13*unit/b+1 : ℕ) : ℝ) / 10^6
  split
  · norm_num
    linarith only [short_bound hx]
  next hb =>
    have hpos := Nat.pos_of_ne_zero hb
    have hden : 10^7*t ≤ 19999997*unit := by unfold b at hpos; omega
    have hu := unit_pos
    have hbu : (0:ℝ) < b := by exact_mod_cast hpos
    have h1 : (b:ℝ) ≤ 10^7 * unit * (1-x) := by
      rw [show (b:ℝ) = 19999997*unit-10^7*(t:ℝ) by
        unfold b
        rw [Nat.cast_sub hden]
        norm_num]
      field_simp at hm
      linarith only [hm]
    have h2 : 0 < 1-x := pos_of_mul_pos_right (hbu.trans_le h1) (by positivity)
    have hn : 10^13 * unit < (10^13*unit/b + 1)*b :=
      (Nat.div_lt_iff_lt_mul hpos).mp (Nat.lt_succ_self _)
    have hh : (10:ℝ)^13 * unit < (↑(10^13*unit/b + 1 : ℕ) : ℝ) * b := by exact_mod_cast hn
    apply (short_inv hx (by linarith only [h2])).trans
    rw [← one_div, div_le_div_iff₀ h2 (by norm_num)]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10^7 * unit by positivity)
    linarith only [hh,mul_le_mul_of_nonneg_left h1
      (show (0:ℝ) ≤ ↑(10^13*unit/b + 1 : ℕ) by positivity)]

theorem money_bound (i j l : ℕ) :
    short (profile (point i j l)) ≤ money (code i j l) / (10^6:ℝ) :=
  money_le _ (profile_one _) (abs_le.mp (uniform i j l)).1

end Grid

end Kondo
