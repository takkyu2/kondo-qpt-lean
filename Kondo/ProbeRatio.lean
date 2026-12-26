module

public import Kondo.OneProbe

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace FilterSpin

open MeasureTheory

variable {V : Type} [Fintype V] {I : Type} [Fintype I]
  {A B X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ} {a : Config V → ℝ}
  {q : Config V → ℝ → ℝ} {c d r s t T : ℝ}

open Readout

theorem amp_pos (u t : ℝ) : 0 < amp u t := by unfold amp; positivity

def tilt (u t : ℝ) := amp u t / amp 0 t

theorem tilt_log (u t : ℝ) : Real.log ((tilt u t)^2) = u*t-u^2/2 := by
  dsimp [tilt,amp]
  rw [mul_div_mul_left _ _ (by positivity),← Real.exp_sub,Real.log_pow,Real.log_exp]
  push_cast
  ring

theorem tilt_pos (u t : ℝ) : 0 < tilt u t := div_pos (amp_pos _ _) (amp_pos _ _)

theorem tilt_eq (u t : ℝ) : amp 0 t * tilt u t = amp u t :=
  mul_div_cancel₀ _ (amp_pos 0 t).ne'

theorem tilt_square (u t : ℝ) : (amp 0 t)^2 * (tilt u t)^2 = (amp u t)^2 := by
  rw [← mul_pow,tilt_eq]

def massOp (a : Config V → ℝ) (t : ℝ) := diagonal (fun i => (amp (a i) t)^2)

theorem mass_eq (a : Config V → ℝ) (t : ℝ) :
    massOp a t = (amp 0 t)^2 • diagonal (fun i => (tilt (a i) t)^2) := by
  rw [massOp,← diagonal_smul]
  apply congrArg diagonal
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,tilt_square]

theorem pair_eq (a : Config V → ℝ) (t : ℝ) (B : Op V) :
    probe a t B = (amp 0 t)^2 •
      (diagonal (fun i => tilt (a i) t) * B * diagonal (fun i => tilt (a i) t)) := by
  ext i j
  simp only [probe,of_apply,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul]
  rw [← tilt_eq (a i),← tilt_eq (a j)]
  ring

end FilterSpin

end Kondo
