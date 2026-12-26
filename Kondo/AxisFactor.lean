module

public import Kondo.AxisSymbol
public import Kondo.AxisCoeff

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


theorem expand (hu : ‖u‖=1) (s : ℝ) (c : ℂ) :
    (den s (u+c):ℂ) = ↑(U s ‖c‖) + conj c*u+c*conj u := by
  have he (z : ℂ) : (↑(‖z‖^2):ℂ) = z*conj z := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [den,U,Complex.ofReal_add,Complex.ofReal_add (1+s^2),he,he,map_add,
    Complex.ofReal_add,Complex.ofReal_one]
  linear_combination Radial.unit u hu

theorem factor (hu : ‖u‖=1) (hs : 0 < s) (c : ℂ) :
    (den s (u+c):ℂ) =
      ↑(top s ‖c‖)*(1-tilt s c*u)*(1-conj (tilt s c)*conj u) := by
  have ht := Complex.ofReal_ne_zero.mpr (top_pos hs ‖c‖).ne'
  have hx := (top_eq hs ‖c‖).2
  have hh : ↑(‖c‖^2) = c*conj c := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [expand hu,← hx,Complex.ofReal_add,Complex.ofReal_div,hh,tilt,map_div₀,map_neg,
    starRingEnd_self_apply,Complex.conj_ofReal]
  field_simp
  linear_combination -c*conj c*(Radial.unit u hu)

theorem factor_gap (hs : 0 < s) (c : ℂ) :
    (gap s ‖c‖:ℂ) = ↑(top s ‖c‖)*(1-tilt s c*conj (tilt s c)) := by
  rw [← (top_eq hs ‖c‖).1,Complex.mul_conj,Complex.normSq_eq_norm_sq,tilt_abs hs,ratio,div_pow]
  have ht := Complex.ofReal_ne_zero.mpr (top_pos hs ‖c‖).ne'
  push_cast
  field_simp

theorem resolve (hu : ‖u‖=1) (hs : 0 < s) (c : ℂ) :
    (gap s ‖c‖:ℂ)/(den s (u+c):ℂ) =
      (1-tilt s c*u)⁻¹ + ((1-conj (tilt s c)*conj u)⁻¹-1) := by
  have hx := tilt_lt hs c
  have ha := geom_nz (by simpa [norm_mul,hu] using hx : ‖tilt s c*u‖ < 1)
  have hb := geom_nz (by simpa [norm_mul,hu] using hx : ‖conj (tilt s c)*conj u‖ < 1)
  have ht := Complex.ofReal_ne_zero.mpr (top_pos hs ‖c‖).ne'
  rw [factor hu hs,factor_gap hs]
  field_simp
  linear_combination tilt s c * conj (tilt s c) * (Radial.unit u hu)

end Axis

end Kondo
