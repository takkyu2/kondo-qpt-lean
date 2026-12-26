module

public import Kondo.WickThermal
public import Kondo.Bare

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Wick

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  (E : Levels (oneBody J)) {T : ℝ}

/-- Annihilation in an eigenmode of the *one-body* matrix −J. -/
def bandOp (o : V → ℕ) (k : V) (s : Bool) : Op V :=
  ∑ i, E.U i k • c o i s

theorem band_line (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (k : V) (s : Bool) :
    Line (kinetic o J) (bandOp E o k s) (E.e k) := by
  have he (j : V) : (∑ i, E.U i k * -J i j) = E.e k * E.U j k := by
    have hm := congrArg (fun M : Matrix V V ℝ => M j k) E.eigen
    rw [Matrix.mul_apply,Matrix.mul_diagonal] at hm
    simp only [oneBody,Matrix.of_apply] at hm
    rw [mul_comm,← hm]
    exact sum_congr rfl fun i _ => by rw [hj i j,mul_comm]
  simp only [Line,bandOp,comm_sum,comm_smul,comm_free ho,← sum_neg_distrib,
    Finset.smul_sum,← neg_smul,smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← Finset.sum_smul,he]

theorem band_back (o : V → ℕ) (i : V) (s : Bool) :
    (∑ k, E.U i k • bandOp E o k s) = c o i s := by
  simp only [bandOp,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  have he (j : V) : (∑ k, E.U i k * E.U j k) = if i = j then (1:ℝ) else 0 := by
    rw [← Matrix.one_apply,← E.right]
    rfl
  simp_rw [← Finset.sum_smul,he]
  simp

theorem band_car (ho : Function.Injective o) (k j : V) (s t : Bool) :
    anti (bandOp E o k s) (c o j t)ᵀ = (if s = t then E.U j k else 0) • (1 : Op V) := by
  rw [anti,bandOp,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [smul_mul_assoc,mul_smul_comm,← smul_add,car_mixed o ho]
  by_cases h : s = t <;> simp [h]

theorem band_zero (ho : Function.Injective o) (k j : V) (s t : Bool) :
    anti (bandOp E o k s) (c o j t) = 0 := by
  simp only [anti,bandOp,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,
    smul_mul_assoc,mul_smul_comm,← smul_add,car o ho,smul_zero,sum_const_zero]

end Wick

end Kondo
