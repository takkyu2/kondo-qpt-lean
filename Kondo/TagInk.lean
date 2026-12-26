module

public import Kondo.TagBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {o : T → ℕ}

def atomTag (i : T) (v : ℝ) : Mat T := diagonal fun a => if a i then v else 1

theorem lift_tag (o : T → ℕ) (i : T) (v : ℝ) :
    tag (lower I o i) v = atomTag i v ⊗ₖ (1 : Matrix I I ℝ) := by
  simp only [tag,lower,kt,mode_trans,Bool.not_false,transpose_one,← mul_kronecker_mul,mode_occ,one_mul]
  rw [← one_kronecker_one (m := Bits T) (n := I) (α := ℝ)]
  ext ⟨a,x⟩ ⟨b,y⟩
  by_cases h : a = b
  · subst b; cases ha : a i <;> simp [atomTag,occ,num,ha,Matrix.one_apply]
  · simp [atomTag,occ,h,Matrix.one_apply]

theorem dye_ins (v : T → ℝ) {s : Finset T} {i : T} (hi : i ∉ s) :
    dye v (insert i s) = atomTag i (v i) * dye v s := by
  rw [dye,atomTag,dye,diagonal_mul_diagonal]
  simp only [Finset.prod_insert hi]

theorem weighs (I : Type) [Fintype I] [DecidableEq I] (o : T → ℕ) :
    Weighs (lower I o) (ink I) := by
  constructor
  · intro v
    simp only [ink,dye,Finset.prod_empty,diagonal_one,one_kronecker_one]
  · intro v i s hi
    rw [lift_tag,ink,ink,dye_ins v hi,← mul_kronecker_mul,one_mul]

end Pulse

end Kondo
