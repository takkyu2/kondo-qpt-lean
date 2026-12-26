module

public import Kondo.PhaseSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

theorem poisson_re (w : ℂ) (hw : ‖w‖ < 1) :
    (poisson w).re = (1-‖w‖^2)/‖1-w‖^2 := by
  have hn : 1-w ≠ 0 := by
    intro h
    exact hw.ne' (by rw [← sub_eq_zero.mp h,norm_one])
  have hp : 0 < Complex.normSq (1-w) := Complex.normSq_pos.mpr hn
  rw [poisson,two_mul,Complex.sub_re,Complex.add_re,Complex.inv_re,Complex.sub_re,
    Complex.one_re,← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  field_simp
  rw [Complex.normSq_sub,Complex.normSq_one,one_mul,Complex.conj_re]
  ring

theorem poisson_close {z : ℂ} (hz : ‖z‖ ≤ 1/2001) :
    (poisson z).re ≤ 1001/1000 := by
  have hh := norm_sub_norm_le (1:ℂ) z
  rw [norm_one] at hh
  have hm := Complex.re_le_norm (1-z)⁻¹
  rw [norm_inv] at hm
  have he : ‖1-z‖⁻¹ ≤ 2001/2000 := by
    rw [inv_le_comm₀ (by linarith : 0 < ‖1-z‖) (by norm_num)]
    norm_num
    linarith
  rw [poisson,two_mul,Complex.sub_re,Complex.add_re,Complex.one_re]
  linarith

omit [NeZero N] in
theorem pow_close {w : ℂ} (hs : 0 < s) (hn : 4000 ≤ N*s)
    (h : (1+s/2)*‖w‖ ≤ 1) : ‖w^N‖ ≤ 1/2001 := by
  have ha := one_add_mul_le_pow (show -2 ≤ s/2 by linarith) N
  have hb := pow_le_one₀ (by positivity) h (n := N)
  rw [mul_pow] at hb
  rw [norm_pow,le_div_iff₀ (by norm_num : (0:ℝ) < 2001),mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith : (2001:ℝ) ≤ (1+s/2)^N)
    (by positivity)).trans hb

end DOS

end Kondo
