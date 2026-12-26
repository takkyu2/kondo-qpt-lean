module

public import Kondo.MeshFermi
public import Kondo.NoiseTri

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Real

variable {n : ℕ} {dt T e α : ℝ} {i j : Fin n}

/-- The contribution going around the time circle is a product of
two bounded real factors in the ordered half of the matrix. -/
def back (dt T e : ℝ) (i : Fin n) := exp ((1/T - (i.val:ℝ)*dt)*e)
def forth (dt T e : ℝ) (j : Fin n) := exp ((j.val:ℝ)*dt*e)*fermi T e

theorem carry (ht : 0 < T) (dt e : ℝ) (i j : Fin n) :
    back dt T e i * forth dt T e j =
      exp (((j.val:ℝ)*dt-i.val*dt)*e) * fermi T (-e) := by
  rw [back,forth,← Mesh.fermi_exp ht e,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
  congr 2
  ring

theorem back_small (he : e ≤ 0) (hd : 0 ≤ dt) (hn : (n:ℝ)*dt = 1/T) (i : Fin n) :
    |back dt T e i| ≤ 1 := by
  unfold back
  rw [abs_of_pos (exp_pos _),exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hd).trans_eq hn)) he

theorem forth_small (he : e ≤ 0) (hd : 0 ≤ dt) (T : ℝ) (j : Fin n) :
    |forth dt T e j| ≤ 1 := by
  rw [forth,abs_mul,abs_of_pos (exp_pos _),abs_of_nonneg (f_pos _ _)]
  exact (mul_le_of_le_one_left (f_pos T e) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) he))).trans (f_le _ _)

end Noise

end Kondo
