module

public import Kondo.MeshMerge
public import Kondo.MeshSpatialPeak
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

open Conduct
variable {m n : ℕ} {dt β s : ℝ}

def omega (m n : ℕ) (dt : ℝ) := merge (lap n dt) (spatial m * spatial m)
def clockD (m n : ℕ) (dt : ℝ) := along (Cube m) (deltaT n dt)
def hop (m n : ℕ) := across (Fin n) (spatial m)

theorem om_sym (m n : ℕ) (dt : ℝ) : (omega m n dt)ᵀ = omega m n dt :=
  merge_sym (lap_sym n dt) (by rw [transpose_mul,spatial_sym])

theorem om_peak (m n : ℕ) (dt : ℝ) : Peak (omega m n dt) (clockD m n dt) :=
  merge_peak (lap_peak n dt) (fold_peak m (0,true))

theorem om_kin (m n : ℕ) (dt : ℝ) :
    omega m n dt = (clockD m n dt)ᵀ * clockD m n dt + hop m n * hop m n := by
  rw [omega,merge,clockD,hop,along_trans]
  simp only [along,across,← mul_kronecker_mul,one_mul,lap]

theorem om_time_comm (m n : ℕ) (dt : ℝ) :
    clockD m n dt * omega m n dt = omega m n dt * clockD m n dt :=
  merge_left (lap_comm _ _) _

theorem om_hop_comm (m n : ℕ) (dt : ℝ) :
    hop m n * omega m n dt = omega m n dt * hop m n :=
  merge_right (mul_assoc _ _ _).symm _

theorem om_fold (m n : ℕ) (dt : ℝ) (d : Six) (hs : 0 < s) :
    ‖across (Fin n) (foldDiff m d) * green (omega m n dt) s‖ ≤ 12/s :=
  (merge_space (lap_peak n dt) (fold_peak m d)).gradient hs (merge_right (fold_comm m d) _)

theorem om_hop (m n : ℕ) (dt : ℝ) (hs : 0 < s) :
    ‖hop m n * green (omega m n dt) s‖ ≤ 36/s := by
  apply from_vec (by positivity)
  rintro f ⟨i,x⟩
  rw [← mulVec_mulVec,hop,across_vec,show 36/s*‖f‖ = 3*(12/s*‖f‖) by ring]
  apply axis_bound
  intro a y
  rw [← across_vec (foldDiff m (a,true)) (green (omega m n dt) s *ᵥ f) i y,mulVec_mulVec]
  apply le_trans (at_le _ _)
  exact (Matrix.linfty_opNorm_mulVec _ _).trans
    (mul_le_mul_of_nonneg_right (om_fold _ _ _ _ hs) (norm_nonneg _))

end Mesh

end Kondo
