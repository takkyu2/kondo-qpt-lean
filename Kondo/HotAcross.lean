module

public import Kondo.HotUnits

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Hot

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X Y B : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m n : ℕ}
  {S R : Finset V} {i j : V}

def reduced (o : V → ℕ) (i : V) (X : Op V) :=
  ∑ a, ∑ b, tile o i b a * X * tile o i a b

theorem reduced_mul (o : V → ℕ) (i : V) (X : Op V) (c d : Orb) :
    reduced o i X * tile o i c d = tile o i c d * reduced o i X := by
  rw [reduced,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul,Finset.mul_sum,sum_eq_single c,sum_eq_single d]
  · rw [mul_assoc,tile_mul,ite_eq_left rfl,← mul_assoc,← mul_assoc,tile_mul,ite_eq_left rfl]
  · intro b _ h
    rw [← mul_assoc,← mul_assoc,tile_mul,ite_eq_right (Ne.symm h),zero_mul,zero_mul]
  · simp
  · intro b _ h
    rw [mul_assoc,tile_mul,ite_eq_right h,mul_zero]
  simp

theorem reduced_comm (o : V → ℕ) (i : V) (X : Op V) {p : Bool} {C : Atom} (hc : Graded p C) :
    reduced o i X * place o i p C = place o i p C * reduced o i X := by
  rw [resolution o i hc]
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,reduced_mul]

end Hot

end Kondo
