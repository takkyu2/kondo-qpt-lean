module

public import Kondo.RouteBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

theorem linear (f g : Z → ℝ) (a : ℝ) (z : Z) :
    stepOp q (fun y => f y + a*g y) z = stepOp q f z + a*stepOp q g z := by
  rw [stepOp,stepOp,stepOp,mul_add q,mul_add a,add_add_add_comm,mul_left_comm q a,
    Finset.mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem step_cap {f : Z → ℝ} {B : ℝ} {z : Z} (hq : 0 ≤ q)
    (hf : ∀ y, Inside (r+1) y → |f y| ≤ B) (hz : Inside r z) :
    |stepOp q f z| ≤ (6+q)*B := by
  have hs : |∑ a, (f (z+E a)+f (z-E a))| ≤ ∑ _ : Axis, (B+B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    exact (abs_add_le _ _).trans (add_le_add (hf _ (inside_step hz a).1) (hf _ (inside_step hz a).2))
  have he : Inside (r+1) z := fun a => (hz a).trans (by omega)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hq]
  simp only [sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  linarith only [hs,mul_le_mul_of_nonneg_left (hf _ he) hq]

end Routes

end Kondo
