module

public import Kondo.ColdApprox
public import Kondo.InterpSpectral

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

theorem mixed_sum (P : V → V → ℝ) (w : V → ℝ) (X : Matrix V V ℝ) :
    ∑ k, w k * mixed X (P k) (P k) =
      ∑ i, ∑ j, Interpolate.coeff P w i j * X i j := by
  simp only [mixed,dotProduct,Matrix.mulVec,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [Interpolate.coeff,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem spin_mass (f η : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    mixed (spin η ω) f f = Readout.mass η ω f := by
  simp only [mixed,dotProduct,Matrix.mulVec,spin,Matrix.of_apply,Readout.mass_eq,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem sum_error (hw : ∀ i, ∑ j, |Interpolate.coeff P w i j| ≤ c)
    (h : ∀ i j, |X i j - Y i j| ≤ r) (hr : 0 ≤ r) :
    (∑ k, w k * mixed Y (P k) (P k)) ≤
      (∑ k, w k * mixed X (P k) (P k)) + Fintype.card V * (c*r) := by
  rw [mixed_sum,mixed_sum,← sub_le_iff_le_add',← sum_sub_distrib,
    ← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hw i) hr)
  rw [Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  exact (le_abs_self _).trans (by
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _))

end Cold

end Kondo
