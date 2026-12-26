module

public import Kondo.MeshGrad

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

theorem om_gap (m : ℕ) (hd : 0 < dt) (he : (n:ℝ)*dt=β) (hs : 0 < s) :
    schur (green (omega m n dt) s) ≤ 12*β/s := by
  rw [schur,green_sym (om_sym m n dt),max_self]
  have hh : along (Cube m) (jump n dt) * clockD m n dt = 1 := by
    rw [clockD,along,along,← mul_kronecker_mul,jump_left n hd,one_mul,one_kronecker_one]
  have hu := (along_bound (Cube m) (jump n dt)).trans ((to_schur _).trans (jump_bound hd he))
  have hv := product_norm hu (om_gradient m n dt hs)
  rw [← mul_assoc,hh,one_mul] at hv
  exact hv.trans_eq (by ring)

theorem physical (m : ℕ) (hd : 0 < dt) (he : (n:ℝ)*dt=β) :
    Frame (omega m n dt) (clockD m n dt) (hop m n) dt β where
  inv := (om_peak m n dt).left
  soft hs := by
    rw [schur,green_sym (om_sym m n dt),max_self]
    exact (om_peak m n dt).norm hs
  temp := om_time m n dt
  space := om_space m n dt
  gap := om_gap m hd he
  hop := (across_schur (Fin n) (spatial m)).trans (spatial_schur m)
  sum := om_kin m n dt
  drift := by
    rw [clockD,along_trans,along,along,← mul_kronecker_mul,one_mul,← add_kronecker,delta_sum n hd,
      smul_kronecker,lap]
  comm := (axes_comm _ _).symm
  adj := by rw [clockD,along_trans,hop,axes_comm]

end Mesh

end Kondo
