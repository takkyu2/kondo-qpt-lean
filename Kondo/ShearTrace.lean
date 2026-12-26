module

public import Kondo.ShearWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

variable [DecidableEq T]
variable {U J : T → Matrix I I ℝ} {W : (T → ℝ) → Finset T → Matrix I I ℝ}
  {L : Bool → Matrix I I ℝ} {q : T → ℝ} {P : Bool → Bool → Duo I}

omit [DecidableEq T] in
theorem paid (x : T → ℝ) (n : ℕ) (a : Bool) (D : Duo I) :
    trace (((∏ i, amp (x i) a a) • D)^n) =
    Real.exp (n * (∑ i, (x i)^2 / 2)) * trace (D^n) := by
  simp only [amp,↓reduceIte,smul_pow,trace_smul,smul_eq_mul,Real.exp_nat_mul,Real.exp_sum]

omit [Fintype I] [DecidableEq I] [DecidableEq T] in
theorem off (x : T → ℝ) (D : Duo I) : (∏ i, amp (x i) false true) • D = D := by
  simp [amp]

theorem Stage.estimate (h : Stage U W J L q P) (x : T → ℝ) (v : Bool → T → ℝ)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    let Z := fun a b => trace ((layer W (march J L P t) (covers x (rates t q) v) a b)^n)
    (Z false true)^2 ≤ Real.exp (n * (∑ i, (x i)^2)) * (Z false false * Z true true) := by
  have he := ((h.gram x v ht).pow n).trace_sq false true
  rw [off,paid,paid,mul_mul_mul_comm,← Real.exp_add,← mul_add,
    ← Finset.sum_div,add_halves] at he
  exact he

end Pulse

end Kondo
