module

public import Kondo.TagCAR

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {o : T → ℕ}

def lower (I : Type) [DecidableEq I] (o : T → ℕ) (i : T) :=
  mode o i false ⊗ₖ (1 : Matrix I I ℝ)

def jump (T : Type) [Fintype T] (C : Matrix I I ℝ) := stripe T ⊗ₖ C

def letter (o : T → ℕ) (i : T) (C : Matrix I I ℝ) :=
  (mode o i true * stripe T) ⊗ₖ C

def engine (o : T → ℕ) (H : Matrix I I ℝ) (C : T → Matrix I I ℝ) :=
  (1 : Mat T) ⊗ₖ H + ∑ i, letter o i (C i)

def dye (v : T → ℝ) (s : Finset T) : Mat T :=
  diagonal fun a => ∏ i ∈ s, if a i then v i else 1

def ink (I : Type) [DecidableEq I] (v : T → ℝ) (s : Finset T) :=
  dye v s ⊗ₖ (1 : Matrix I I ℝ)

def vac (T I : Type) [Fintype T] [DecidableEq I] :=
  (diagonal (fun a : Bits T => if a = down T then 1 else 0) : Mat T) ⊗ₖ (1 : Matrix I I ℝ)

omit [Fintype I] [Fintype T] [DecidableEq I] in
theorem kt {A B : Type} (U : Matrix A A ℝ) (V : Matrix B B ℝ) : (U ⊗ₖ V)ᵀ = Uᵀ ⊗ₖ Vᵀ := rfl

theorem lower_ext (ho : Function.Injective o) : Exterior (lower I o) := by
  have h := ann_ext ho
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [lower,← mul_kronecker_mul,h.nil]
    simp
  · intro i j
    simp only [lower,← mul_kronecker_mul,one_mul,h.skew i j]
    ext; simp
  · intro i j hij
    simp only [lower,Matrix.transpose_one,kt,← mul_kronecker_mul,one_mul,h.cross i j hij]
    ext; simp

theorem vacant (o : T → ℕ) (i : T) :
    lower I o i * vac T I = 0 := by
  have he : mode o i false * (diagonal (fun a : Bits T => if a = down T then 1 else 0) : Mat T) = 0 := by
    ext x y
    rw [mul_diagonal]
    by_cases h : y = down T
    · subst y
      rw [← transpose_apply (mode _ _ _),mode_trans]
      simp [mode,down]
    · simp [h]
  rw [lower,vac,← mul_kronecker_mul,he]
  simp

end Pulse

end Kondo
