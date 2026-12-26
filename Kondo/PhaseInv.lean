module

public import Kondo.PhaseRatio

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

theorem hub_norm (hs : 0 < s) (z : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖(hub s ‖z‖:ℂ)+conj z*u‖^2 = hub s ‖z‖ * (s^2+‖z+u‖^2) := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_add,
    Complex.normSq_add,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq (conj z * u),
    norm_mul,Complex.norm_conj,hu,mul_one,Complex.normSq_eq_norm_sq z,
    Complex.normSq_eq_norm_sq u,hu]
  rw [map_mul,starRingEnd_self_apply,Complex.mul_re (hub s ‖z‖:ℂ),Complex.ofReal_re,Complex.ofReal_im]
  linarith only [hub_quad hs ‖z‖]

theorem ratio_denom (hs : 0 < s) (z : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖1-ratio s z*u‖^2 = (s^2+‖z+u‖^2)/hub s ‖z‖ := by
  have hp := hub_pos hs (norm_nonneg z)
  have hp' : (hub s ‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [show 1-ratio s z*u = ((hub s ‖z‖:ℂ) + conj z*u)/(hub s ‖z‖:ℂ) by
    unfold ratio; field_simp; ring]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,div_pow,hub_norm hs z hu]
  field_simp

theorem ratio_pole (hs : 0 < s) (z : ℂ) {u : ℂ} (hu : ‖u‖ = 1) :
    (s^2+‖z+u‖^2)⁻¹ = (poisson (ratio s z*u)).re / gapD s ‖z‖ := by
  have hp := hub_pos hs (norm_nonneg z)
  have hd := gapD_pos hs ‖z‖
  have hh : ‖ratio s z*u‖ < 1 := by rw [norm_mul,hu,mul_one]; exact ratio_lt hs z
  rw [poisson_re _ hh,ratio_denom hs z hu,norm_mul,hu,mul_one,ratio_norm hs,div_pow]
  have hv : 0 < s^2+‖z+u‖^2 := by positivity
  field_simp
  linarith only [hub_det hs ‖z‖]

theorem one_angle (hs : 0 < s) (hn : 4000 ≤ N*s) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (∑ j : ZMod N, (s^2+‖z+root j‖^2)⁻¹) ≤ N*(1001/1000)/gapD s ‖z‖ := by
  simp only [ratio_pole hs z (root_norm _),← Finset.sum_div,poisson_sum N _ (ratio_lt hs z)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (poisson_close (pow_close hs hn (ratio_scale hs hz))) (by positivity))
    (gapD_pos hs _).le

end DOS

end Kondo
