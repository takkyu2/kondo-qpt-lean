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

theorem smooth_square (n : ℕ) (hd : 0 < dt) (hs : 0 < s) (he : e ≠ 0) :
    Rows (smooth n dt s e) (6*dt*s^3*weight e) := by
  have hr := rho_pos hs e
  exact (square_both (smooth_schur n dt e hs) (smooth_abs hd hs e)
    (by positivity) (smooth_rate hd he hs)).1

theorem filtered_square [NeZero n] (ht : 0 < T) (hd : 0 < dt) (hn : (n:ℝ)*dt = 1/T)
    (hs : 0 < s) (he : e ≠ 0) (h : Near dt e) :
    Rows (filtered n dt T s e)ᵀ (4*dt*s*weight e) := by
  have hl := line_norm ht hd hn he h
  have hr := rho_pos hs e
  have hu := smooth_schur n dt e hs
  exact (square_both (schur_prod hu hl) (entry_mul hu (line_abs ht hd hn e) hd.le)
    (by positivity) (filtered_rate hd he hs)).2

end Mesh

end Kondo
