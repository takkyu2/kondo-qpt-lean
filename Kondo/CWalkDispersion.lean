module

public import Kondo.CWalkScore
public import Kondo.CubeQ

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem rad_square (j : Period m) :
    rad j ^ 2 = 2 + 2*(root j^2).re := by
  rw [rad,Complex.sq_norm,Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    norm_pow,root_norm,one_mul,Complex.conj_re]
  ring

theorem dispersion (k : CubeFreq m) : cubeE k ^ 2 = 6 - score (grid m k) := by
  rw [cubeE,sq_sqrt (by positivity),Fin.sum_univ_three,rad_square,rad_square,rad_square]
  change 2+2*(root (freq k 0)^2).re + (2+2*(root (freq k 1)^2).re) +
    (2+2*(root (freq k 2)^2).re) = 6 - score (freq k)
  simp only [score,wave,Complex.neg_re,Complex.add_re]
  ring

theorem drift_abs (k : Cube m) : |drift k| ≤ 1 := by
  have h1 : ‖wave k‖ ≤ 3 := by
    unfold wave
    rw [norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans (by norm_num [norm_pow]))
  have h2 := (Complex.abs_re_le_norm _).trans h1
  rw [drift,score,abs_div,abs_mul]
  norm_num
  linarith

theorem DOS_eq (hs : 0 < s) (m : ℕ) :
    qSq (cubeJ m) 0 s = τ (fun k : Cube m => (s^2+6-score k)⁻¹) := by
  rw [(DOS.cube_modes 0).q cube_symm hs,avg,τ,← Fintype.card_congr (grid m),
    ← Equiv.sum_comp (grid m) (fun k => (s^2+6-score k)⁻¹)]
  simp only [dispersion,← add_sub_assoc]

end CWalk

end Kondo
