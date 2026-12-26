module

public import Kondo.BitPort

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I D : Type} [Fintype T] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

theorem port_block (x y : Bits T) (A : Mat T) (B : Matrix I I ℝ) :
    (port I x)ᵀ * ((A ⊗ₖ B) * port I y) = A x y • B := by
  ext i j
  rw [port_left,port_right]
  rfl

omit [Fintype D] [DecidableEq D] in
theorem port_rows {X Y : Matrix (Bits T × I) D ℝ}
    (he : ∀ x : Bits T, ((port I x)ᵀ * X : Matrix I D ℝ) = (port I x)ᵀ * Y) : X = Y := by
  ext ⟨x,i⟩ d
  rw [← port_left x X,he,port_left]

theorem port_apply (x : Bits T) (A : Mat T) (B : Matrix I I ℝ) :
    (A ⊗ₖ B) * port I x = ∑ y, A y x • (port I y * B) := by
  apply port_rows
  intro y
  rw [port_block,Matrix.mul_sum]
  have hh (z : Bits T) : (port I y)ᵀ * (A z x • (port I z * B)) =
      if y=z then A z x • B else 0 := by
    rw [Matrix.mul_smul,← Matrix.mul_assoc,port_id]
    split <;> simp
  simp [hh]

theorem port_diag (x : Bits T) (a : Bits T → ℝ) (B : Matrix I I ℝ) :
    (diagonal a ⊗ₖ B) * port I x = a x • (port I x * B) := by
  rw [port_apply,Finset.sum_eq_single x]
  · rw [diagonal_apply_eq]
  · intro y _ hy; simp [hy]
  · simp

theorem port_plain (x : Bits T) (B : Matrix I I ℝ) :
    ((1 : Mat T) ⊗ₖ B) * port I x = port I x * B := by
  rw [← diagonal_one,port_diag,one_smul]

theorem port_mode (x : Bits T) (p : T → ℕ) (i : T) (B : Matrix I I ℝ) :
    (mode p i true ⊗ₖ B) * port I x =
    if x i then 0 else before p i x • (port I (flip i x) * B) := by
  rw [port_apply,Finset.sum_eq_single (flip i x)]
  · simp only [← Matrix.transpose_apply (mode _ _ _) x (flip i x),mode_trans]
    cases hi : x i <;> simp [mode,hi]
  · intro y _ hy
    rw [← Matrix.transpose_apply (mode p i true) x y,mode_trans]
    simp [mode,Ne.symm hy]
  · simp

theorem port_letter (x : Bits T) (p : T → ℕ) (i : T) (B : Matrix I I ℝ) :
    letter p i B * port I x =
    if x i then 0 else (before p i x * sProd x) • (port I (flip i x) * B) := by
  have h : letter p i B = (mode p i true ⊗ₖ B) * jump T (1 : Matrix I I ℝ) := by
    rw [letter,jump,← mul_kronecker_mul,Matrix.mul_one]
  rw [h,Matrix.mul_assoc,jump,stripe,port_diag,Matrix.mul_one,Matrix.mul_smul,port_mode]
  split <;> simp [smul_smul,mul_comm (sProd x)]

end Pulse

end Kondo
