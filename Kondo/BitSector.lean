module

public import Kondo.BitSeal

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

def row (I : Type) [DecidableEq I] (x : Bits T) := (port I x)ᵀ

def singleBit (i : T) := flip i (down T)

theorem row_kron (x : Bits T) (B : Mat T) (D : Matrix I I ℝ) :
    row I x * (B ⊗ₖ D) = ∑ y, B x y • (D * row I y) := by
  apply port_ext
  intro z
  rw [row,Matrix.mul_assoc,port_block,Matrix.sum_mul]
  have he (y : Bits T) : B x y • (D * row I y) * port I z =
      if y=z then B x z • D else 0 := by
    rw [Matrix.smul_mul,Matrix.mul_assoc,row,port_id]
    split
    · subst z; simp
    simp
  simp [he]

theorem row_plain (x : Bits T) :
    row I x * ((1 : Mat T) ⊗ₖ A) = A * row I x := by
  rw [row_kron]
  simp [Matrix.one_apply,ite_smul]

theorem row_record (x : Bits T) :
    row I x * record o A C =
    A * row I x + ∑ i, if x i then before o i x • (C i * row I (flip i x)) else 0 := by
  rw [record,Matrix.mul_add,row_plain,Matrix.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by
    rw [row_kron]
    cases hi : x i <;> simp [mode,hi,ite_smul]

theorem row_empty :
    row I (down T) * record o A C = A * row I (down T) := by
  rw [row_record]; simp [down]

theorem row_single (j : T) :
    row I (singleBit j) * record o A C =
    A * row I (singleBit j) + C j * row I (down T) := by
  rw [row_record,Finset.sum_eq_single j]
  · have hb : before o j (singleBit j) = 1 := by
      rw [singleBit,before_flip]
      simp [before,down,sig]
    rw [hb,singleBit,flip_here,flip_twice]
    simp [down]
  · intro i _ hn
    simp [singleBit,flip_there hn,down]
  · simp

theorem row_zero (j : T) : row I (singleBit j) * port I (down T) = 0 := by
  have h : singleBit j ≠ down T := fun he => by
    have := congrFun he j; simp [singleBit,down] at this
  rw [row,port_id,ite_eq_right h]

theorem row_exp (t : ℝ) :
    row I (down T) * half o A C t = exp (t • A) := by
  rw [half,← Matrix.mul_assoc,← inter_exp (row_empty o A C).symm,Matrix.mul_assoc,
    row,port_id,ite_eq_left rfl,Matrix.mul_one]

end Pulse

end Kondo
