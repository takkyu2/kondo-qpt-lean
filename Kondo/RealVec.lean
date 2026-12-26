module

public import Kondo.MixedR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp

namespace Flow

variable {I V : Type} [Fintype I] [Fintype V]

def vec (x : I → ℝ) := fun i => (x i : ℂ)

def mat (M : Matrix I V ℝ) : Matrix I V ℂ := Matrix.of fun i j => (M i j : ℂ)

def size (x : I → ℝ) := Real.sqrt (∑ i, x i ^ 2)

theorem size_eq (x : I → ℝ) : size x = len (vec x) := by
  simp [size,len,vec,Real.norm_eq_abs]

theorem size_sq (x : I → ℝ) : size x ^ 2 = ∑ i, x i^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem nonneg (x : I → ℝ) : 0 ≤ size x := Real.sqrt_nonneg _

theorem size_add (x y : I → ℝ) : size (x+y) ≤ size x + size y := by
  have he : vec (x+y) = vec x + vec y := by ext i; simp [vec]
  rw [size_eq,size_eq,size_eq,he]
  exact len_add _ _

theorem dot_le (x y : I → ℝ) : |x ⬝ᵥ y| ≤ size x * size y := by
  apply le_of_sq_le_sq _ (mul_nonneg (nonneg _) (nonneg _))
  rw [sq_abs,mul_pow,size_sq,size_sq]
  exact sum_mul_sq_le_sq_mul_sq univ x y

theorem contract (x y : I → ℝ) (h : ∀ i, |x i| ≤ |y i|) : size x ≤ size y := by
  apply le_of_sq_le_sq _ (nonneg _)
  rw [size_sq,size_sq]
  refine sum_le_sum fun i _ => ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

theorem applied {M : Matrix I V ℝ} {k : ℝ} (h : Bound (mat M) k) (x : V → ℝ) :
    size (M *ᵥ x) ≤ k * size x := by
  have he : vec (M *ᵥ x) = mat M *ᵥ vec x := by
    ext i
    simp [vec,mat,Matrix.mulVec,dotProduct]
  rw [size_eq,size_eq,he]
  exact h.2 _

theorem dot_sq (x : I → ℝ) : x ⬝ᵥ x = size x ^ 2 := by rw [size_sq]; simp [dotProduct,sq]

theorem size_iso [DecidableEq V] {U : Matrix I V ℝ} (h : Uᵀ * U = 1)
    (x : V → ℝ) : size (U *ᵥ x) = size x := by
  apply (sq_eq_sq₀ (nonneg _) (nonneg _)).mp
  rw [← dot_sq,← dot_sq,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec,h,Matrix.one_mulVec]

theorem size_cont {f : ℝ → I → ℝ} (h : ∀ i, Continuous fun t => f t i) :
    Continuous (fun t => size (f t)) :=
  Real.continuous_sqrt.comp (continuous_finsetSum _ (fun i _ => (h i).pow 2))

end Flow

end Kondo
