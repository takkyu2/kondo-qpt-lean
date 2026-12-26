module

public import Kondo.InfoFrame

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

def gram (U : Matrix I I ℝ) (p : I → ℝ) := U * diagonal p * Uᵀ

def source (U : Matrix I I ℝ) (p d : I → ℝ) := Matrix.of fun i x =>
  Real.sqrt (p i) * U x i / d x

theorem gram_eq (U : Matrix I I ℝ) (p : I → ℝ) (x y : I) :
    gram U p x y = ∑ i, p i * U x i * U y i := by
  rw [gram,Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem column (h : Uᵀ * U = 1) (i j : I) :
    ∑ x, U x i * U x j = if i = j then 1 else 0 := by
  change (Uᵀ * U) i j = _
  rw [h,Matrix.one_apply]

theorem source_frame (h : Uᵀ * U = 1) (hp : ∀ i, 0 < p i) (hd : ∀ x, 0 < d x) :
    Frame (source U p d) (fun x => d x^2) p := by
  intro i j
  calc
    _ = Real.sqrt (p i) * Real.sqrt (p j) * ∑ x, U x i * U x j := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun x _ => ?_
      simp only [source,Matrix.of_apply]
      have hx := hd x
      field_simp
    _ = _ := by
      rw [column h]
      split_ifs with he
      · subst j
        rw [mul_one,Real.mul_self_sqrt (hp i).le]
      rw [mul_zero]

theorem source_norm (U : Matrix I I ℝ) (d : I → ℝ) (hp : ∀ i, 0 < p i) (x : I) :
    ∑ i, (source U p d i x)^2 = gram U p x x/d x^2 := by
  rw [gram_eq,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [source,Matrix.of_apply,div_pow,mul_pow,Real.sq_sqrt (hp i).le]
  ring

end Info

end Kondo
