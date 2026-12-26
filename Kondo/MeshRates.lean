module

public import Kondo.MeshSmooth
public import Kondo.MeshWeight

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {e s dt : ℝ}

theorem cap_le (e : ℝ) (hs : 0 < s) : s^2/(rho s e)^2 ≤ 1 := by
  rw [div_le_one (sq_pos_of_pos (rho_pos hs e)),rho_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rho_ge (e : ℝ) (hs : 0 < s) : s ≤ rho s e := by
  apply le_of_sq_le_sq _ (rho_pos hs e).le
  rw [rho_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem rho_abs (e : ℝ) (hs : 0 < s) : |e| ≤ rho s e := by
  apply le_of_sq_le_sq _ (rho_pos hs e).le
  rw [rho_sq,sq_abs]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem smooth_rate (hd : 0 < dt) (he : e ≠ 0) (hs : 0 < s) :
    s^2/(rho s e)^2 * (6*dt*s^2/rho s e) ≤ 6*dt*s^3*weight e := by
  have hr := rho_pos hs e
  have hp := sq_pos_of_ne_zero he
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (e^2)⁻¹ ≤ weight e from le_add_of_nonneg_left zero_le_one) (by positivity : 0 ≤ 6*dt*s^3))
  field_simp
  have hh := mul_le_mul (rho_ge e hs) (pow_le_pow_left₀ (abs_nonneg _) (rho_abs e hs) 2)
    (sq_nonneg _) hr.le
  rw [sq_abs] at hh
  rw [le_div_iff₀ hp]
  nlinarith only [hh]

theorem filtered_rate (hd : 0 < dt) (he : e ≠ 0) (hs : 0 < s) :
    s^2/(rho s e)^2 * (4/|e|) * (s^2/(rho s e)^2*dt) ≤ 4*dt*s*weight e := by
  have hr := rho_pos hs e
  have ha := abs_pos.mpr he
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (show (e^2)⁻¹ ≤ weight e from le_add_of_nonneg_left zero_le_one) (by positivity : 0 ≤ 4*dt*s))
  rw [← sq_abs e]
  field_simp
  have hh := mul_le_mul (pow_le_pow_left₀ hs.le (rho_ge e hs) 3)
    (rho_abs e hs) (abs_nonneg _) (pow_nonneg hr.le _)
  nlinarith only [hh]

end Mesh

end Kondo
