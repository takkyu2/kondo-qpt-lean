module

public import Kondo.MeshPrinciple
public import Kondo.MeshPrimitive

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem green_time_sym (n : ℕ) (dt s : ℝ) : (green (lap n dt) s)ᵀ = green (lap n dt) s := by
  rw [green,transpose_nonsing_inv,mass,transpose_add,transpose_smul,transpose_one,lap_sym]

theorem green_time_abs (hd : 0 < dt) (hs : 0 < s) (i j : Fin n) :
    |green (lap n dt) s i j| ≤ 6*dt/s := by
  let G := green (lap n dt) s
  have he : G = G * deltaT n dt * jump n dt := by rw [mul_assoc,jump_right _ hd,mul_one]
  have hu : ‖G * deltaT n dt‖ ≤ 12/s := by
    rw [show G * deltaT n dt = deltaT n dt * G from
      ((lap_peak n dt).comm hs (lap_comm n dt)).symm]
    exact lap_gradient _ _ hs
  change |G i j| ≤ _
  rw [he,Matrix.mul_apply]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  simp only [abs_mul,jump_abs hd,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right ((row_le _ _).trans hu)
    (by positivity : 0 ≤ dt/2)).trans_eq (by ring)

theorem green_time_bound (n : ℕ) (dt : ℝ) (hs : 0 < s) :
    schur (green (lap n dt) s) ≤ 1/s^2 := by
  rw [schur,green_time_sym,max_self]
  exact (lap_peak n dt).norm hs

end Mesh

end Kondo
