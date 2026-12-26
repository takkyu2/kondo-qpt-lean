module

public import Kondo.MeshJoint
public import Kondo.MeshFrame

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

theorem om_gradient (m n : ℕ) (dt : ℝ) (hs : 0 < s) :
    ‖clockD m n dt * green (omega m n dt) s‖ ≤ 12/s :=
  (om_peak m n dt).gradient hs (om_time_comm m n dt)

theorem om_time (m n : ℕ) (dt : ℝ) (hs : 0 < s) :
    schur (green (omega m n dt) s * (clockD m n dt)ᵀ) ≤ 12/s := by
  have he : (clockD m n dt)ᵀ = -(along (Cube m) (turn n)ᵀ * clockD m n dt) := by
    rw [clockD,along_trans,delta_trans]
    simp only [along,← mul_kronecker_mul,one_mul]
    ext ⟨i,x⟩ ⟨j,y⟩
    simp
  have hc : (clockD m n dt)ᵀ * omega m n dt = omega m n dt * (clockD m n dt)ᵀ := by
    simpa only [transpose_mul,om_sym] using congrArg Matrix.transpose (om_time_comm m n dt).symm
  apply schur_bound
  · rw [← (om_peak m n dt).comm hs hc,he,neg_mul,norm_neg,mul_assoc]
    have ht : ‖along (Cube m) (turn n)ᵀ‖ ≤ 1 := (along_bound (Cube m) (turn n)ᵀ).trans ((to_schur _).trans
      (by rw [schur_sym]; exact turn_schur n))
    exact (product_norm ht (om_gradient m n dt hs)).trans_eq (one_mul _)
  rw [transpose_mul,transpose_transpose,green_sym (om_sym m n dt)]
  exact om_gradient m n dt hs

theorem om_space (m n : ℕ) (dt : ℝ) (hs : 0 < s) :
    schur (green (omega m n dt) s * hop m n) ≤ 36/s := by
  have he : (hop m n)ᵀ = hop m n := by rw [hop,across_trans,spatial_sym]
  apply schur_bound
  · rw [← (om_peak m n dt).comm hs (om_hop_comm m n dt)]
    exact om_hop m n dt hs
  rw [transpose_mul,he,green_sym (om_sym m n dt)]
  exact om_hop m n dt hs

end Mesh

end Kondo
