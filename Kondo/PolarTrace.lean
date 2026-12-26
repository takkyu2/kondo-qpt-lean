module

public import Kondo.PolarBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Kondo

namespace Mirror

open Kondo.Fold

variable {I : Type} [Fintype I] {X P Q : Matrix I I ℝ}

theorem block_trace (A B C D : Matrix I I ℝ) :
    trace (fromBlocks A B C D) = trace A + trace D := by
  simp [trace,Fintype.sum_sum_type]

def pair (X Y : Matrix I I ℝ) : ℝ := trace (Xᵀ * Y)

theorem pair_swap (X A B : Matrix I I ℝ) :
    pair X (A*X*Bᵀ) = pair Xᵀ (B*Xᵀ*Aᵀ) := by
  simp only [pair,transpose_transpose]
  rw [← trace_transpose,transpose_mul,transpose_transpose,transpose_mul,
    transpose_mul,transpose_transpose,trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem Polar.cross (h : Polar X P Q) (A B : Matrix I I ℝ) :
    2 * pair X (A*X*Bᵀ) ≤ pair P (A*P*Aᵀ) + pair Q (B*Q*Bᵀ) := by
  have hx := pos_product h.blocks.1
    (transport_pos h.blocks.2 (fromBlocks A 0 0 B))
  simp only [fromBlocks_transpose,fromBlocks_multiply,transpose_zero,mul_zero,zero_mul,
    zero_add,add_zero,neg_zero,neg_mul,mul_neg,block_trace,trace_add,trace_neg] at hx
  have hy := pair_swap X A B
  simp only [pair,transpose_transpose,real_pos_trans h.left,
    real_pos_trans h.right] at hy ⊢
  linarith only [hx,hy]

theorem Polar.left_eq (h : Polar X P Q) (A : Matrix I I ℝ) :
    pair X (A*X) = pair P (A*P) := by
  rw [pair,pair,trace_mul_comm,trace_mul_comm Pᵀ,Matrix.mul_assoc,Matrix.mul_assoc,
    real_pos_trans h.left,h.ll]

theorem Polar.right_eq (h : Polar X P Q) (B : Matrix I I ℝ) :
    pair X (X*Bᵀ) = pair Q (B*Q) := by
  rw [pair,pair,← Matrix.mul_assoc,← h.rr,real_pos_trans h.right,
    ← trace_transpose (Q * Q * Bᵀ),transpose_mul,transpose_transpose,transpose_mul,
    real_pos_trans h.right,trace_mul_comm,Matrix.mul_assoc,trace_mul_cycle' Q Q B,trace_mul_cycle' B Q Q]

theorem Polar.norms (h : Polar X P Q) :
    pair P P = pair X X ∧ pair Q Q = pair X X := by
  constructor
  · simpa only [one_mul] using (h.left_eq 1).symm
  simpa only [one_mul,transpose_one,mul_one] using (h.right_eq 1).symm

end Mirror

end Kondo
