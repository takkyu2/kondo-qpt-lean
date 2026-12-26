module

public import Kondo.QuadBits

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] {o : T → ℕ}
    {A : Matrix I I ℝ} {C : T → Matrix I I ℝ} {t : ℝ} {i j : T}

variable {E : Type} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [ContinuousAdd E] [ContinuousSMul ℝ E]

def coeffSum (w : T → ℝ) (M : Bits T → E) (n : ℕ) :=
  ∑ x, (if count x = n then switches x w else 0) • M x

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
theorem coeff_zero (w : T → ℝ) (M : Bits T → E) : coeffSum w M 0 = M (down T) := by
  rw [coeffSum,sum_eq_single_of_mem (down T) (mem_univ _)]
  · simp [switches,down,count]
  exact fun x _ h => by rw [ite_eq_right (mt count_zero h),zero_smul]

theorem switches_quad (w : T → ℝ) (M : Bits T → E) :
    Quad (fun s : ℝ => ∑ x, switches x (s • w) • M x) (M (down T)) (coeffSum w M 1)
      (coeffSum w M 2) := by
  simp_rw [switches_scale]
  rw [← coeff_zero w M]
  exact Quad.sum univ (fun x _ => (Quad.monomial (switches x w) (count x)).fixed (M x))

end Pulse

end Kondo
