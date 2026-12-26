module

public import Kondo.BitDouble
public import Kondo.BitTransport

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

def twin (A : Matrix I I ℝ) := A ⊗ₖ (1 : Matrix I I ℝ)
def twinR (A : Matrix I I ℝ) := (1 : Matrix I I ℝ) ⊗ₖ A

include h in
theorem double_ink (x : Bits T) (w : T → ℝ) :
    (ink I (w ∘ l) univ ⊗ₖ ink I (w ∘ r) univ) * doublePort I l r x =
    switches x w • doublePort I l r x := by
  rw [doublePort,← mul_kronecker_mul,port_ink,port_ink,smul_kronecker,kronecker_smul,
    smul_smul,switch_both h]

include h in
theorem double_jump (x : Bits T) (C : Matrix I I ℝ) :
    (jump U C ⊗ₖ jump U C) * doublePort I l r x =
    sProd x • (doublePort I l r x * (C ⊗ₖ C)) := by
  rw [jump,stripe,doublePort,← mul_kronecker_mul,port_diag,port_diag,
    smul_kronecker,kronecker_smul,smul_smul,mul_kronecker_mul,both_parities h]

omit [Fintype T] in
theorem double_drift (x : Bits T) (l r : U → T) (A B : Matrix I I ℝ) :
    drift ((1 : Mat U) ⊗ₖ A) ((1 : Mat U) ⊗ₖ B) * doublePort I l r x =
    doublePort I l r x * drift A B := by
  simp only [drift,doublePort,Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_one,port_plain]

include h in
omit [Fintype T] in
theorem double_left (x : Bits T) (i : U) (C : Matrix I I ℝ) :
    twin (letter (ordering U) i C) * doublePort I l r x = if x (l i) then 0 else
      (before (ordering U) i (x ∘ l) * sProd (x ∘ l)) •
        (doublePort I l r (flip (l i) x) * twin C) := by
  obtain ⟨hl,hr⟩ := flip_first h x i
  simp only [twin,doublePort,hl,hr,← mul_kronecker_mul,port_letter,Matrix.one_mul,Matrix.mul_one]
  cases he : x (l i) <;> simp [he,smul_kronecker]

include h in
omit [Fintype T] in
theorem double_right (x : Bits T) (i : U) (C : Matrix I I ℝ) :
    twinR (letter (ordering U) i C) * doublePort I l r x = if x (r i) then 0 else
      (before (ordering U) i (x ∘ r) * sProd (x ∘ r)) •
        (doublePort I l r (flip (r i) x) * twinR C) := by
  obtain ⟨hr,hl⟩ := flip_first (swap_sides h) x i
  simp only [twinR,doublePort,hl,hr,← mul_kronecker_mul,port_letter,Matrix.one_mul,Matrix.mul_one]
  cases he : x (r i) <;> simp [he,kronecker_smul]

end Pulse

end Kondo
