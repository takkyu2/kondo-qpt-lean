module

public import Kondo.MeshSquare
public import Kondo.WickPairing

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℝ}
  {a b r : ℝ}
variable {dt s : ℝ}

def raw (dt : ℝ) (A : Matrix I I ℝ) := fun i j => A i j / dt

omit [DecidableEq I]

theorem unit_rows (hd : 0 < dt) (hs : 0 < s) (ha : Rows A (4*(6*dt*s^3))) (i : I) :
    size (fun j => A i j / Real.sqrt (dt*s)) ≤ 8192*s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  simp only [div_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  exact (ha i).trans (by nlinarith only [show 0 < dt*s^3 by positivity])

theorem unit_cols (hd : 0 < dt) (hs : 0 < s) (hb : Rows Bᵀ (4*(4*dt*s))) (j : I) :
    size (fun i => B i j * Real.sqrt (dt*s) / dt) ≤ 8192*s := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [size_sq]
  simp only [div_pow,mul_pow,Real.sq_sqrt (mul_pos hd hs).le,← Finset.sum_div,← Finset.sum_mul]
  rw [div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (hb j) (mul_pos hd hs).le).trans
    (by nlinarith only [show 0 < dt^2*s^2 by positivity])

def factors (hd : 0 < dt) (hs : 0 < s) (ha : Rows A (4*(6*dt*s^3)))
    (hb : Rows Bᵀ (4*(4*dt*s))) : Wick.Factor I (raw dt (A * B)) (8192*s) where
  row i j := A i j / Real.sqrt (dt*s)
  col j i := B i j * Real.sqrt (dt*s) / dt
  pos := by positivity
  eq i j := by
    have hp : 0 < Real.sqrt (dt*s) := by positivity
    rw [dotProduct,raw,Matrix.mul_apply,Finset.sum_div]
    refine sum_congr rfl fun k _ => ?_
    field_simp
  rows := unit_rows hd hs ha
  cols := unit_cols hd hs hb

end Mesh

end Kondo
