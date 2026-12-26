module

public import Kondo.ThermoDual

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Info

open Thermo

variable {V : Type} [Fintype V] {I : Type} [Fintype I] [DecidableEq I]
  {A B X Y : Op V} {U R C D : Matrix I I ℝ} {p q d α β m : I → ℝ} {w : I → I → ℝ}
  {a b u v t T : ℝ}

def Frame (U : Matrix I I ℝ) (α p : I → ℝ) :=
  ∀ i j, ∑ x, α x * U i x * U j x = if i = j then p i else 0

omit [DecidableEq I] in
theorem square_sum (f : I → ℝ) :
    (∑ i, f i)^2 = ∑ i, ∑ j, f i * f j := by
  rw [sq,Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem Frame.form (h : Frame U α p) (f : I → ℝ) :
    (∑ x, α x * (∑ i, U i x * f i)^2) = ∑ i, p i * (f i)^2 := by
  simp only [square_sum,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  calc
    _ = ∑ j, (∑ x, α x*U i x*U j x)*(f i*f j) := by
      simp only [Finset.sum_mul]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [h _ _,sq]

theorem Frame.left (h : Frame U α p) (C : Matrix I I ℝ) :
    (∑ x, α x * ∑ j, (∑ i, U i x * C i j)^2) = ∑ i, ∑ j, p i * (C i j)^2 := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => h.form (fun i => C i j)

theorem Frame.right (h : Frame U α p) (C : Matrix I I ℝ) :
    (∑ x, α x * ∑ i, (∑ j, U j x * C i j)^2) = ∑ i, ∑ j, p j * (C i j)^2 := by
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => h.form (C i)

end Info

end Kondo
