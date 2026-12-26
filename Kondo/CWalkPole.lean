module

public import Kondo.CWalkSize
public import Kondo.RevMass

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

open Conduct Levels

def pole (y : Cube m) (s : ℝ) := ‖freeR (cubeJ m) s y 0‖^2

theorem pole_int (hd : 0 < d) (y : Cube m) : IntegrableOn (pole y) (Ioi d) :=
  tail_integrable cube_symm hd _ _

theorem pole_eq (y : Cube m) (d : ℝ) :
    tails d (pole y) = 2*Cubic.kernel m d y := by
  rw [Cubic.kernel,kernel_symmetric cube_symm]
  unfold tails pole freeK freeTail
  norm_num
  ring

theorem pole_le (y : Cube m) (hs : 0 < s) : pole y s ≤ 4/3 :=
  (single_le_sum (f := fun i => pole i s) (fun _ _ => sq_nonneg _)
    (mem_univ y)).trans (cube_q 0 hs)

theorem onsite_eq (x : Cube m) (hs : 0 < s) :
    ‖freeR (cubeJ m) s x x‖^2 = s^2*qSq (cubeJ m) x s^2 := by
  have ha := congrArg Complex.re (bubble_sign cube_symm (cube_bip m) hs x x)
  rw [(cube_bip m).1] at ha
  simp only [Complex.mul_re,Complex.ofReal_one,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at ha
  have hb := Complex.normSq_eq_norm_sq (freeR (cubeJ m) s x x)
  rw [Complex.normSq_apply] at hb
  rw [← mul_pow,← on_site cube_symm hs]
  linarith only [ha,hb]


theorem support (m : ℕ) (hs : 0 < s) : s^2*qSq (cubeJ m) 0 s ≤ 1 := by
  have hh := free_col cube_symm hs (0 : Cube m)
  rw [← one_div,le_div_iff₀ (by positivity),mul_comm] at hh
  exact hh

end CWalk

end Kondo
