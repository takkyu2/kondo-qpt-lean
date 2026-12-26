module

public import Kondo.QuadGram
public import Kondo.QuadExtract

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



open Choi Fold

variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

def center (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :=
  ∑ x : Bits T, switches x w • sliceGram A C o t x

theorem center_quad (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :
    Quad (fun s : ℝ => center A C o t (s • w)) 1
      (linearGram A C o t w) (quadraticGram A C o t w) := by
  have h := switches_quad w (sliceGram A C o t)
  rw [gram_vac,singles,doubles] at h
  simpa only [center,linearGram,oneGram,singletonFlow,quadraticGram,gram_two,
    ite_smul,smul_ite,smul_zero,sliceGram] using h

theorem center_eq (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :
    center A C o t w = (exp ((-t) • A))ᵀ * transfer o A C t w * exp ((-t) • A) := by
  simp only [center,sliceGram,strip_zero,word_sum,transpose_mul,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,mul_assoc]

theorem center_undress (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (w : T → ℝ) :
    transfer o A C t w = (exp (t • A))ᵀ * center A C o t w * exp (t • A) := by
  rw [center_eq,neg_smul,← mul_assoc _ (_ * _) _,← mul_assoc,← transpose_mul,exp_cancel,
    transpose_one,one_mul,mul_assoc,exp_cancel,mul_one]

end Pulse

end Kondo
