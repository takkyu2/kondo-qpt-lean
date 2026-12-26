module

public import Kondo.CubeWave

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {m : ℕ}

def cosStep {N : ℕ} [NeZero N] (j : ZMod N) := root j + conj (root j)

def waveStep (k : CubeFreq m) (y : Cube m) (a : Axis) :=
  (gauge y a : ℂ) * cosStep (freq k a)

theorem cube_hop (x : Cube m) (k : CubeFreq m) (y : Cube m) :
    (hopping (cubeJ m) *ᵥ cubeWave x k) y =
      (∑ a, waveStep k y a) * cubeWave x k y := by
  rw [cubeJ,bonds_action,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp [cubeWave_step,waveStep,cosStep]
  ring

theorem waveStep_shift (k : CubeFreq m) (y : Cube m) (d : Axis × Bool) (a : Axis) :
    waveStep k (step y d) a =
      if d.1 < a then -waveStep k y a else waveStep k y a := by
  simp only [waveStep,gauge_step]
  split <;> simp

theorem pi_cancel (w : Axis → ℂ) :
    ∑ a, w a * (∑ b, if a < b then -w b else w b) = ∑ a, (w a)^2 := by
  simp [Fin.sum_univ_three]
  ring

theorem cube_hop_sq (x : Cube m) (k : CubeFreq m) (y : Cube m) :
    (hopping (cubeJ m) *ᵥ (hopping (cubeJ m) *ᵥ cubeWave x k)) y =
      (∑ a, (waveStep k y a)^2) * cubeWave x k y := by
  rw [show (hopping (cubeJ m) *ᵥ cubeWave x k) =
      fun z => (∑ a, waveStep k z a) * cubeWave x k z from funext (cube_hop x k),
    cubeJ,bonds_action,Fintype.sum_prod_type,← pi_cancel,Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_bool,waveStep_shift,cubeWave_step,↓reduceIte,Bool.false_eq_true,
    mul_one,mul_neg,root_neg]
  unfold waveStep cosStep
  ring

end DOS

end Kondo
