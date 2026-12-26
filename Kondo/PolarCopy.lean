module

public import Kondo.CrossGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Mirror

open Kondo.Fold

variable {I W : Type} [Fintype I] [Fintype W] {X P Q : Matrix I I ℝ}
  {A B : W → Matrix I I ℝ} {J K : W → W → ℝ}

theorem pair_comm (X Y : Matrix I I ℝ) : pair X Y = pair Y X := by
  rw [pair,pair,← trace_transpose,transpose_mul,transpose_transpose]

theorem pair_cross (X A B : Matrix I I ℝ) :
    pair (A * X) (X * B) = pair X (Aᵀ * X * Bᵀᵀ) := by
  simp only [pair,transpose_mul,transpose_transpose,Matrix.mul_assoc]

theorem Polar.copyL (h : Polar X P Q) (A B : Matrix I I ℝ) :
    pair (A * X) (B * X) = pair (A * P) (B * P) := by
  simpa only [pair,transpose_mul,Matrix.mul_assoc] using h.left_eq (Aᵀ * B)

theorem Polar.copyR (h : Polar X P Q) (A B : Matrix I I ℝ) :
    pair (X * A) (X * B) = pair (Aᵀ * Q) (Bᵀ * Q) := by
  have he : pair (X*A) (X*B) = pair X (X*(A*Bᵀ)ᵀ) := by
    rw [pair,pair,transpose_mul,transpose_mul,transpose_transpose,
      Matrix.mul_assoc,trace_mul_comm Aᵀ]
    simp only [Matrix.mul_assoc]
  rw [he,h.right_eq]
  simp only [pair,transpose_mul,transpose_transpose,Matrix.mul_assoc]

def direct (J : W → W → ℝ) (A : W → Matrix I I ℝ) (X : Matrix I I ℝ) :=
  ∑ i, ∑ j, J i j * pair (A i * X) (A j * X)

def bridge (K : W → W → ℝ) (A B : W → Matrix I I ℝ) (X : Matrix I I ℝ) :=
  ∑ i, ∑ j, K i j * pair (A i * X) (X * B j)

def usual (A : W → Matrix I I ℝ) := ∀ i j, (A i)ᵀ * A j = A i * (A j)ᵀ

theorem Polar.connect (h : Polar X P Q) (hk : (Matrix.of K).PosSemidef)
    (A B : W → Matrix I I ℝ) :
    2 * bridge K A B X ≤ bridge K A A P + bridge K B B Q := by
  simpa only [bridge,pair_cross] using h.schwarz hk (fun i => (A i)ᵀ) (fun i => (B i)ᵀ)

omit [Fintype W] in
theorem usual.rhs (ha : usual A) (X : Matrix I I ℝ) (i j : W) :
    pair ((A i)ᵀ * X) ((A j)ᵀ * X) = pair (A i * X) (A j * X) := by
  rw [pair,pair,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc,
    Matrix.mul_assoc,← Matrix.mul_assoc (A i),← ha,Matrix.mul_assoc]

end Mirror

end Kondo
