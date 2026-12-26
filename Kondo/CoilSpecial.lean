module

public import Kondo.CoilExact

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


variable (hv : 165 < N)
include hv

theorem scale_axis (hn : n < 163) : B N n 1 1 = -↑(val axisB n) := by
  have he := belt N n
  rw [scale_adj hv (by omega),scale_skew hv hn,scale_in hv (by omega),
    scale_in hv (by omega)] at he
  have hh : (axisB n:ℂ)+innerA (n+1)+skewB n=9*innerA n+adj n := by
    exact_mod_cast (verified_at signs (by omega : n < 164)).2.2.2.1
  simp only [val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,pow_succ,div_mul_eq_div_div] at he ⊢
  linear_combination he+hh/9^n

theorem scale_outer (hn : n < 163) : A N n 2 (-1) = ↑(val farA n) := by
  have hh : (farA n:ℂ)+axisB n=2*innerA n := by
    exact_mod_cast (verified_at signs (by omega : n < 164)).2.2.2.2.1
  rw [outer,scale_axis hv hn,scale_in hv (by omega)]
  unfold val
  push_cast
  linear_combination -hh/9^n

theorem scale_far (hn : n < 162) : B N n 3 (-1) = ↑(val farB n) := by
  have he := three (by omega : n+3<N)
  rw [scale_axis hv (by omega),scale_outer hv (by omega)] at he
  have hh : ((n:ℂ)+1)*(farB n+axisB n)=2*farA (n+1) := by
    exact_mod_cast (verified_at signs (by omega : n < 164)).2.2.2.2.2.1
  simp only [val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,pow_succ,div_mul_eq_div_div] at he ⊢
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ hn'
  linear_combination he-hh/9^n

theorem scale_last (hn : n < 162) : B N n 2 1 = ↑(val lastB n) := by
  have he := slant (by omega : n+2<N)
  rw [scale_skew hv (by omega),scale_outer hv (by omega)] at he
  have hh : ((n:ℂ)+1)*(lastB n+skewB n)=farA (n+1) := by
    exact_mod_cast (verified_at signs (by omega : n < 164)).2.2.2.2.2.2
  simp only [val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,pow_succ,div_mul_eq_div_div] at he ⊢
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ hn'
  linear_combination he-hh/9^n

end Coil

end Kondo
