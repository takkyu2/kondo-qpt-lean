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

def jointMat (U R : Matrix I I ℝ) (d : I → ℝ) := Uᵀ * diagonal d * R

theorem jointMat_eq (U R : Matrix I I ℝ) (d : I → ℝ) (i j : I) :
    jointMat U R d i j = ∑ x, U x i * d x * R x j := by
  rw [jointMat,Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply]

theorem norm_row (U : Matrix I I ℝ) (p : I → ℝ) (i : I) :
    (U*diagonal p*Uᵀ) i i = ∑ j, p j * (U i j)^2 := by
  rw [Matrix.mul_apply]
  simp only [mul_diagonal,transpose_apply]
  exact sum_congr rfl fun _ _ => by ring

theorem joint_row (hu : Uᵀ * U = 1)
    (he : U*diagonal p*Uᵀ = diagonal d*(R*diagonal q*Rᵀ)*diagonal d)
    (i : I) : ∑ j, q j * (jointMat U R d i j)^2 = p i := by
  rw [← norm_row]
  have hh : jointMat U R d * diagonal q * (jointMat U R d)ᵀ = diagonal p := by
    calc
      _ = Uᵀ * (diagonal d*(R*diagonal q*Rᵀ)*diagonal d) * U := by
        simp only [jointMat,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
      _ = _ := by rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul,
        Matrix.mul_assoc,hu,mul_one]
  rw [hh,diagonal_apply_eq]

theorem joint_col (hu : U * Uᵀ = 1) (R : Matrix I I ℝ) (d : I → ℝ) (j : I) :
    ∑ i, (jointMat U R d i j)^2 = ∑ x, d x^2 * (R x j)^2 := by
  have hh : (jointMat U R d)ᵀ * jointMat U R d = Rᵀ * diagonal (fun x => d x^2) * R := by
    simp only [jointMat,transpose_mul,diagonal_transpose,transpose_transpose,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᵀ,hu,one_mul,← Matrix.mul_assoc (diagonal d),
      diagonal_mul_diagonal]
    simp only [sq]
  have ht := congrArg (fun B : Matrix I I ℝ => B j j) hh
  rw [Matrix.mul_apply,Matrix.mul_apply] at ht
  simp only [mul_diagonal,transpose_apply] at ht
  simp only [sq]
  rw [ht]
  exact sum_congr rfl fun _ _ => by ring

end Info

end Kondo
