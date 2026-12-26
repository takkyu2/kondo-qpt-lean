module

public import Kondo.GramScore

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V T : Type} [Fintype V] [Fintype T] {o : T → ℕ}
  {A : Op V} {C : T → Op V} {t k d : ℝ} {i j : T}

def sliceGram (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (x : Fold.Bits T) :=
  (strip o A C t x 0)ᵀ * strip o A C t x 0

open Choi Fold

theorem gram_vac (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) :
    sliceGram A C o t (down T) = 1 := by simp [sliceGram,strip_vac]

theorem gram_two (A : Op V) (C : T → Op V) (o : T → ℕ) (t : ℝ) (i j : T) :
    twoGram A C o t i j =
      if i ≠ j then sliceGram A C o t (twoBit i j) else 0 := by
  by_cases h : i = j
  · simp [twoGram,doubleFlow,h]
  simp only [twoGram,doubleFlow,ite_eq_left (show i ≠ j from h),ite_eq_right h,transpose_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,before_sq,one_smul,sliceGram]

end Pulse

end Kondo
