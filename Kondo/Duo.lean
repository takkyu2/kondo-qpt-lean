module

public import Kondo.Dirac

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def duo (i j : V) (X Y : Atom) := atSite i X * atSite j Y

theorem duo_flip (h : i ≠ j) (X Y : Atom) : duo i j X Y = duo j i Y X :=
  disjoint_sites h _ _

theorem duo_trans (h : i ≠ j) (X Y : Atom) : (duo i j X Y)ᵀ = duo i j Xᵀ Yᵀ := by
  rw [duo,transpose_mul,lift_transpose,lift_transpose,disjoint_sites h.symm,duo]

theorem duo_left (h : i ≠ j) (A B X : Atom) :
    duo i j A B * atSite i X = duo i j (A * X) B := by
  rw [duo,duo,lift_mul,mul_assoc,disjoint_sites h.symm,mul_assoc]

theorem duo_right (i j : V) (A B X : Atom) :
    duo i j A B * atSite j X = duo i j A (B * X) := by
  rw [duo,duo,lift_mul,mul_assoc]

theorem duo_mul (h : i ≠ j) (A B X Y : Atom) :
    duo i j A B * duo i j X Y = duo i j (A * X) (B * Y) := by
  rw [show duo i j X Y = atSite i X * atSite j Y from rfl,← mul_assoc,duo_left h,duo_right]

theorem duo_away (hi : i ≠ k) (hj : j ≠ k) (A B X : Atom) :
    duo i j A B * atSite k X = atSite k X * duo i j A B := by
  rw [duo,mul_assoc,disjoint_sites hj,← mul_assoc,disjoint_sites hi,mul_assoc]

@[simp] theorem duo_zero (i j : V) (A : Atom) : duo i j 0 A = 0 := by simp [duo]
@[simp] theorem duo_zero' (i j : V) (A : Atom) : duo i j A 0 = 0 := by simp [duo]

theorem duo_smul (i j : V) (A B : Atom) (r : ℝ) :
    duo i j (r • A) B = r • duo i j A B := by
  rw [duo,lift_smul,smul_mul_assoc,duo]

theorem duo_smul' (i j : V) (A B : Atom) (r : ℝ) :
    duo i j A (r • B) = r • duo i j A B := by
  rw [duo,lift_smul,mul_smul_comm,duo]

theorem tensor_trace (A : V → Atom) : trace (tensorOp A) = ∏ i : V, trace (A i) := by
  simp only [Matrix.trace,diag_apply,tensorOp_apply]
  exact (Fintype.prod_sum (κ := fun _ => Orb) (fun i b => A i b b)).symm

def numOutside (i j : V) : ℝ :=
  ∏ _ ∈ (Finset.univ.erase i).erase j, trace (1 : Atom)

theorem duo_trace (h : i ≠ j) (X Y : Atom) :
    trace (duo i j X Y) = trace X * trace Y * numOutside i j := by
  rw [duo,← tensorOp_local,← tensorOp_local,tensorOp_mul,tensor_trace,
    ← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase _ _
      (show j ∈ univ.erase i by simp [Ne.symm h])]
  simp only [h,Ne.symm h,↓reduceIte,one_mul,mul_one,numOutside,mul_assoc]
  congr 2
  apply prod_congr rfl
  intro k hk
  rw [ite_eq_right (mem_erase.mp (mem_erase.mp hk).2).1,ite_eq_right (mem_erase.mp hk).1,one_mul]

theorem proj_zero (ht : Aᵀ = A) (hs : A * A = A) (h : trace A = 0) : A = 0 := by
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,ht,hs,h]

theorem proj_same (hta : Aᵀ = A) (htb : Bᵀ = B) (hsa : A * A = A)
    (hsb : B * B = B) (hle : A * B = A) (h : trace A = trace B) : A = B := by
  symm
  apply sub_eq_zero.mp
  have he := congrArg Matrix.transpose hle
  rw [transpose_mul,hta,htb] at he
  apply proj_zero
  · rw [transpose_sub,hta,htb]
  · rw [sub_mul,mul_sub,mul_sub,hsa,hsb,he,hle]
    abel
  · rw [trace_sub,h,sub_self]

end Kondo
