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

omit [Fintype I] [DecidableEq I] in
theorem sub_kron {S : Type} (A B : Matrix S S ℝ) (D : Matrix I I ℝ) :
    (A-B) ⊗ₖ D = A ⊗ₖ D - B ⊗ₖ D := by
  ext; simp [sub_mul]

theorem lower_jump (o : T → ℕ) (i : T) (C : Matrix I I ℝ) :
    lower I o i * jump T C = -(jump T C * lower I o i) := by
  simp only [lower,jump,← mul_kronecker_mul,one_mul,mul_one,odd]
  ext; simp

theorem lower_letter (ho : Function.Injective o) (i j : T) (C : Matrix I I ℝ) :
    lower I o i * letter o j C - letter o j C * lower I o i = if i=j then jump T C else 0 := by
  simp only [lower,letter,← mul_kronecker_mul,one_mul,mul_one,← sub_kron,contraction ho]
  split <;> simp [jump]

theorem lower_engine (ho : Function.Injective o) (i : T) (H : Matrix I I ℝ)
    (C : T → Matrix I I ℝ) :
    lower I o i * engine o H C - engine o H C * lower I o i = jump T (C i) := by
  have h1 : lower I o i * ((1 : Mat T) ⊗ₖ H) = ((1 : Mat T) ⊗ₖ H) * lower I o i := by
    simp only [lower,← mul_kronecker_mul,one_mul,mul_one]
  rw [engine,mul_add,add_mul,h1,add_sub_add_left_eq_sub,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp only [lower_letter ho,Finset.sum_ite_eq,mem_univ,↓reduceIte]

end Pulse

end Kondo
