module

public import Kondo.BitLabel
public import Kondo.BitCross

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T U I : Type} [Fintype T] [Fintype U] [Fintype I] [DecidableEq I]
  {l r : U → T} (h : Function.Bijective (Sum.elim l r))

def crossing (q : U → ℝ) (C : U → Matrix I I ℝ) :=
  ∑ i, (q i)^2 • (C i ⊗ₖ C i)

def middle (q : U → ℝ) (A B : Matrix I I ℝ) (C : U → Matrix I I ℝ) :=
  drift ((1 : Mat U) ⊗ₖ A) ((1 : Mat U) ⊗ₖ B) +
  ∑ i, channel q C i ⊗ₖ channel q C i

def emit (C : U → Matrix I I ℝ) :=
  mergeSide h (fun i => twin (letter (ordering U) i (C i)))
    (fun i => twinR (letter (ordering U) i (C i)))

include h in
theorem tracks (q : U → ℝ) (A B : Matrix I I ℝ) (C : U → Matrix I I ℝ) (x : Bits T) :
    middle q A B C * doublePort I l r x =
      doublePort I l r x * (drift A B + sProd x • crossing q C) := by
  simp only [middle,Matrix.add_mul,Matrix.mul_add,double_drift,channel,smul_kronecker,
    kronecker_smul,smul_smul,Matrix.sum_mul,Matrix.smul_mul,double_jump h,
    crossing,sq,Finset.smul_sum,Matrix.mul_sum,Matrix.mul_smul]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by rw [mul_comm _ (sProd x)])

omit [Fintype I] in
theorem middle_emit (q : U → ℝ) (A B : Matrix I I ℝ) (C : U → Matrix I I ℝ) :
    middle q A B C + ∑ i, emit h C i =
      drift (engine (ordering U) A C) (engine (ordering U) B C) +
        ∑ i, channel q C i ⊗ₖ channel q C i := by
  simp only [middle,emit,merge_sum,engine,drift,twin,twinR,add_kronecker,kronecker_add]
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.add_apply,kronecker_apply,Matrix.sum_apply,Finset.sum_mul,Finset.mul_sum]
  abel

end Pulse

end Kondo
