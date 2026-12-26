module

public import Kondo.MeshKernel
public import Kondo.MeshRates
public import Kondo.MeshSquare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

theorem fast_cost [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (he : e ≠ 0) (h : Near dt e) :
    schur (fast n dt T s e) ≤ 8*weight e := by
  have hl := line_norm ht hd hn he h
  have hu := smooth_le n dt e hs
  apply le_trans (schur_sub _ _)
  refine (add_le_add hl (schur_prod hu (schur_prod hu hl))).trans ?_
  exact le_trans (le_of_eq (show 4/|e| + 1*(1*(4/|e|)) = 8*(1/|e|) by ring))
    (mul_le_mul_of_nonneg_left (weight_abs he) (by norm_num))

theorem fast_abs (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (e : ℝ) (i j : Fin n) :
    |fast n dt T s e i j| ≤ 2*dt := by
  have hl := line_abs ht hd hn e
  have hu := smooth_le n dt e hs
  have hk := entry_mul hu hl hd.le
  exact (sub_entry hl (entry_mul hu hk (by positivity)) i j).trans_eq (by ring)

theorem fast_square [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (he : e ≠ 0) (h : Near dt e) :
    Rows (fast n dt T s e) (16*dt*weight e) ∧ Rows (fast n dt T s e)ᵀ (16*dt*weight e) :=
  square_both (fast_cost ht hd hn hs he h) (fast_abs ht hd hn hs e)
    (by positivity) (le_of_eq (by ring))

end Mesh

end Kondo
