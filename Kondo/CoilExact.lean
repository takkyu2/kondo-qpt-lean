module

public import Kondo.CoilDigits
public import Kondo.CoilHops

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


def val (b : ℕ → ℕ) (n : ℕ) : ℝ := b n/(9:ℝ)^n

variable (hv : 165 < N)

include hv in
theorem scale_adj (hn : n < 164) :
    B N n 0 0 = ↑(val adj n) := by
  rw [first]
  congr 1
  have hx := (verified_at signs hn).1
  have hh : 3*(adj n:ℝ)+digit (n+1)=9*digit n := by exact_mod_cast hx
  rw [Reverse.delta,exact_moment moment_check (by omega : n ≤ 164+1) (by omega),
    exact_moment moment_check (by omega : n+1 ≤ 164+1) (by omega),pow_succ,val]
  field_simp
  linarith only [hh]

include hv in
theorem scale_in (hn : n < 164) :
    A N n 1 0 = -↑(val innerA n) := by
  have he := face N n
  rw [anchor,scale_adj hv hn,exact_moment moment_check (by omega : n ≤ 164+1) (by omega)] at he
  have hh : 2*(innerA n:ℂ)+adj n=digit n := by exact_mod_cast (verified_at signs hn).2.1
  simp only [val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at he ⊢
  linear_combination he/2+hh/(2*9^n)

include hv in
theorem scale_skew (hn : n < 163) : B N n 2 0 = -↑(val skewB n) := by
  have he := two (by omega : n+2<N)
  rw [scale_adj hv (by omega),scale_in hv (by omega)] at he
  have hh : ((n:ℂ)+1)*(skewB n+adj n)=innerA (n+1) := by
    exact_mod_cast (verified_at signs (by omega : n < 164)).2.2.1
  simp only [val,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,pow_succ,div_mul_eq_div_div] at he ⊢
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ hn'
  linear_combination he+hh/9^n

end Coil

end Kondo
