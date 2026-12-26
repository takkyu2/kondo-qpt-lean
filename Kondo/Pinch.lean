module

public import Kondo.OneProbe

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I T : Type}

variable {A : Matrix I I ℝ} {q : I → (T → ℝ) → ℝ} {c : T → ℝ}

def wash (a : T → I → ℝ) (S : Finset T) : Matrix I I ℝ →ₗ[ℝ] Matrix I I ℝ where
  toFun A := Matrix.of fun i j => (∏ k ∈ S, overlap (a k i) (a k j)) * A i j
  map_add' A B := by ext; simp [mul_add]
  map_smul' r A := by ext; simp [mul_left_comm]

theorem wash_entry (a : T → I → ℝ) (S : Finset T) (A : Matrix I I ℝ) (i j : I) :
    wash a S A i j = (∏ k ∈ S, overlap (a k i) (a k j)) * A i j := rfl

theorem wash_next (a : T → I → ℝ) {S : Finset T} {t : T} (ht : t ∉ S) :
    wash a (insert t S) A = mask (a t) (wash a S A) := by
  ext i j
  simp only [wash_entry,prod_insert ht,mask,of_apply,mul_assoc]

theorem wash_diag [DecidableEq I] (a : T → I → ℝ) (S : Finset T) (f : I → ℝ) :
    wash a S (diagonal f) = diagonal f := by
  ext i j
  by_cases h : i = j <;> simp [wash_entry,h,overlap]

def Quad (q : I → (T → ℝ) → ℝ) (c : T → ℝ) :=
  ∀ i y k, ∃ b d, ∀ t : ℝ, q i (Function.update y k t) = b + d*t + c k*t^2

def shifted (a : T → I → ℝ) (S : Finset T) (i : I) (y : T → ℝ) :=
  fun k => if k ∈ S then a k i else y k

theorem mix_coord (a : T → I → ℝ) (S : Finset T) (i : I) (k : T)
    (y : T → ℝ) (t : ℝ) (hk : k ∉ S) :
    shifted a S i (Function.update y k t) = Function.update (shifted a S i y) k t := by
  funext j
  by_cases h : j = k <;> simp [shifted,h,hk]

theorem mix_add (a : T → I → ℝ) (S : Finset T) (i : I) (k : T) (y : T → ℝ) :
    shifted a (insert k S) i y = Function.update (shifted a S i y) k (a k i) := by
  funext j
  by_cases h : j = k <;> simp [shifted,h]

end Readout

end Kondo
