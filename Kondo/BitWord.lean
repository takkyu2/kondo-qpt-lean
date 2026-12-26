module

public import Kondo.BitSector
public import Kondo.BitTransport

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (o : T → ℕ)
    (A : Matrix I I ℝ) (C : T → Matrix I I ℝ)

def historyOp (t : ℝ) (x : Bits T) := row I x * half o A C t

theorem historyOp_empty (t : ℝ) : historyOp o A C t (down T) = exp (t • A) :=
  row_exp o A C t

theorem ink_sum (w : T → ℝ) :
    ink I w univ = ∑ x : Bits T, switches x w • (port I x * row I x) := by
  conv =>
    lhs
    rw [← mul_one (ink _ _ _),← port_bank (T := T),Matrix.mul_sum]
  exact sum_congr rfl fun x _ => by rw [← Matrix.mul_assoc,port_ink,Matrix.smul_mul,row]

theorem word_sum (t : ℝ) (w : T → ℝ) :
    transfer o A C t w = ∑ x : Bits T,
      switches x w • ((historyOp o A C t x)ᵀ * historyOp o A C t x) := by
  rw [transfer,ink_sum,Matrix.mul_sum,Matrix.sum_mul]
  exact sum_congr rfl fun x _ => by
    simp only [historyOp,row,transpose_mul,transpose_transpose,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_assoc]

theorem switches_zero (x : Bits T) :
    switches x 0 = if x = down T then 1 else 0 := by
  split
  · subst x; simp [switches,down]
  rename_i h
  obtain ⟨i,hi⟩ := Fold.count_pos (Nat.pos_of_ne_zero (mt count_zero h))
  exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

theorem transfer_zero (t : ℝ) :
    transfer o A C t 0 = (exp (t • A))ᵀ * exp (t • A) := by
  simp [word_sum,switches_zero,ite_smul,historyOp_empty]

end Pulse

end Kondo
