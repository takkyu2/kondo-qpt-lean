module

public import Kondo.ColdSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cold

open Diffusion

variable {V : Type} [Fintype V] {o : V → ℕ} {J K P : V → V → ℝ} {η q w f : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {X Y : Matrix V V ℝ}
  {a b c d s r z g T : ℝ}

open Interpolate

def Stable (P : V → V → ℝ) (w : V → ℝ) :=
  ∀ i, ∑ j, |coeff P w i j| ≤ 1

theorem orthogonal (he : Readout.Eigen K P q) (f w : V → ℝ) (i j : V) :
    coeff P (fun k => f k*w k) i j = ∑ t, coeff P f i t * coeff P w t j := by
  unfold coeff
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  have h (u t : V) : f k * P k i * P k t * (w u * P u t * P u j) =
      f k * P k i * w u * P u j * (P k t * P u t) := by ring
  simp only [h,← Finset.mul_sum,he.1,mul_ite,mul_one,mul_zero,sum_ite_eq,
    mem_univ,↓reduceIte]
  ring

theorem Stable.mul (he : Readout.Eigen K P q) (hf : Stable P f) (hw : Stable P w) :
    Stable P (fun k => f k*w k) := by
  intro i
  simp only [orthogonal he]
  apply (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ _)).trans
  rw [sum_comm]
  refine (sum_le_sum ?_).trans (hf i)
  intro t _
  simp only [abs_mul,← Finset.mul_sum]
  exact mul_le_of_le_one_right (abs_nonneg _) (hw t)

end Cold

end Kondo
