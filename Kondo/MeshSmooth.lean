module

public import Kondo.MeshDecomp
public import Kondo.MeshCut
public import Kondo.MeshTimeBound

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

def smooth (n : ℕ) (dt s e : ℝ) := s^2 • green (lap n dt) (rho s e)

theorem smooth_schur (n : ℕ) (dt e : ℝ) (hs : 0 < s) :
    schur (smooth n dt s e) ≤ s^2/(rho s e)^2 := by
  rw [smooth,schur_scale,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (green_time_bound n dt (rho_pos hs e)) (sq_nonneg _)).trans_eq
    (by ring)

theorem smooth_le (n : ℕ) (dt e : ℝ) (hs : 0 < s) : schur (smooth n dt s e) ≤ 1 := by
  refine (smooth_schur n dt e hs).trans ?_
  rw [div_le_one (sq_pos_of_pos (rho_pos hs e)),rho_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem smooth_abs (hd : 0 < dt) (hs : 0 < s) (e : ℝ) (i j : Fin n) :
    |smooth n dt s e i j| ≤ 6*dt*s^2/rho s e := by
  rw [smooth,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (green_time_abs hd (rho_pos hs e) i j)
    (sq_nonneg _)).trans_eq (by ring)

end Mesh

end Kondo
