module

public import Kondo.BitStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : Matrix I I ℝ} {B : Matrix D D ℝ} {R : Matrix D I ℝ}

theorem inter_pow (h : B * R = R * A) (n : ℕ) : B^n * R = R * A^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

theorem inter_exp (h : B * R = R * A) (t : ℝ) :
    exp (t • B) * R = R * exp (t • A) := by
  have he : (t • B) * R = R * (t • A) := by rw [Matrix.smul_mul,Matrix.mul_smul,h]
  have ha := expSeries_hasSum_exp (𝕂 := ℝ) (t • A)
  have hb := expSeries_hasSum_exp (𝕂 := ℝ) (t • B)
  simp only [expSeries_apply_eq] at ha hb
  have hl := (continuous_id.matrix_mul (continuous_const (y := R))).continuousAt.tendsto.comp hb
  have hr := ((continuous_const (y := R)).matrix_mul continuous_id).continuousAt.tendsto.comp ha
  simp only [Function.comp_def, id_eq, Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul, inter_pow he] at hl hr
  exact tendsto_nhds_unique hl hr

theorem port_trace (h : Rᵀ * R = 1) (A : Matrix I I ℝ) (n : ℕ) (hn : n ≠ 0) :
    trace ((R * A * Rᵀ)^n) = trace (A^n) := by
  have hm : R * A * Rᵀ * R = R * A := by rw [Matrix.mul_assoc,h,Matrix.mul_one]
  obtain _|n := n
  · contradiction
  rw [pow_succ,← Matrix.mul_assoc ((R * A * Rᵀ)^n) (R * A),← Matrix.mul_assoc,
    inter_pow hm,Matrix.trace_mul_cycle,← Matrix.mul_assoc,h,Matrix.one_mul,pow_succ]

end Pulse

end Kondo
