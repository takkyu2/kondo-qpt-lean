module

public import Kondo.InfoGram
public import Kondo.InfoMat
public import Kondo.InfoNorm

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

theorem source_pair (U R : Matrix I I ℝ) (hd : ∀ x, 0 < d x)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (i j : I) :
    (joint (fun x => d x^2) (source U p d) (source R q (fun _ => 1)) i j)^2 =
      q j * (jointMat U R d i j)^2 * p i := by
  have he : joint (fun x => d x^2) (source U p d) (source R q (fun _ => 1)) i j =
      Real.sqrt (p i) * Real.sqrt (q j) * jointMat U R d i j := by
    rw [joint,jointMat_eq,Finset.mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [source,Matrix.of_apply,div_one]
    have hx := hd x
    field_simp
  rw [he,mul_pow,mul_pow,Real.sq_sqrt (hp i).le,Real.sq_sqrt (hq j).le]
  ring

theorem source_common (hd : ∀ x, 0 < d x) (hp : ∀ i, 0 < p i)
    (he : gram U p = diagonal d*gram R q*diagonal d) (x : I) :
    ∑ i, (source U p d i x)^2 = gram R q x x := by
  rw [source_norm U d hp,he,mul_diagonal,diagonal_mul]
  have hx := hd x
  field_simp

theorem weighted (hu : U * Uᵀ = 1) (R : Matrix I I ℝ) (d p : I → ℝ) :
    (∑ i, ∑ j, p j * (jointMat U R d i j)^2) = ∑ x, gram R p x x * d x^2 := by
  rw [sum_comm]
  simp only [← Finset.mul_sum,joint_col hu,gram_eq,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Info

end Kondo
