module

public import Kondo.CubeHop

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

def rad {N : ℕ} [NeZero N] (j : ZMod N) := ‖1 + root j ^ 2‖

def cubeE (k : CubeFreq m) := Real.sqrt (∑ a, rad (freq k a)^2)

theorem cosStep_sq {N : ℕ} [NeZero N] (j : ZMod N) :
    cosStep j ^ 2 = (rad j:ℂ)^2 := by
  have hu : root j * conj (root j) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,root_norm,one_pow,Complex.ofReal_one]
  have hm : 1 + (root j)^2 = root j * cosStep j := by
    rw [cosStep,mul_add,hu,sq,add_comm]
  have hr : conj (cosStep j) = cosStep j := by simp [cosStep,add_comm]
  rw [rad,hm,norm_mul,root_norm,one_mul,← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,hr,sq]

theorem waveStep_sq (k : CubeFreq m) (y : Cube m) (a : Axis) :
    waveStep k y a ^ 2 = (rad (freq k a):ℂ)^2 := by
  rw [waveStep,mul_pow,sq (gauge _ _ : ℂ),← Complex.ofReal_mul,gauge_sq,Complex.ofReal_one,
    one_mul,cosStep_sq]

theorem cube_modes (x : Cube m) :
    Modes (cubeJ m) x cubeE (cubeWave x) := by
  refine ⟨fun _ => Real.sqrt_nonneg _,?_,fun y => ?_,?_⟩
  · intro k
    simp [cubeWave,standing]
  · rw [cubeWave_sum]; split <;> simp
  intro k
  funext y
  rw [cube_hop_sq,Pi.smul_apply,smul_eq_mul,cubeE,← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity),Complex.ofReal_sum]
  simp only [waveStep_sq,Complex.ofReal_pow]

theorem rad_le (k : CubeFreq m) (a : Axis) : rad (freq k a) ≤ cubeE k := by
  unfold cubeE
  apply Real.le_sqrt_of_sq_le
  exact single_le_sum (f := fun b => rad (freq k b)^2) (fun b _ => sq_nonneg _) (mem_univ a)

end DOS

end Kondo
