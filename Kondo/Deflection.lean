module

public import Kondo.QuadCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix NNReal
open MeasureTheory ProbabilityTheory Real

namespace Kondo

namespace Readout

variable {I : Type} [Fintype I] {V : Type} [Fintype V] {T : Type} [Fintype T]
  {η : V → ℝ} {K : V → V → ℝ}
  {F G : T → V → ℝ} {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem damp_entry {A : Op V} (a : T → Config V → ℝ) (b : T → ℝ)
    (h : ∀ t, comm (diagonal (a t)) A = b t • A) :
    wash a univ A = exp (-(∑ t, b t^2)/8) • A := by
  ext i j
  rw [wash_entry,Matrix.smul_apply,smul_eq_mul]
  by_cases he : A i j = 0
  · simp [he]
  have hh (t : T) : a t i - a t j = b t := by
    have hz := congrArg (fun M : Op V => M i j) (h t)
    simp only [comm,Matrix.sub_apply,diagonal_mul,mul_diagonal,Matrix.smul_apply,
      smul_eq_mul] at hz
    rw [mul_comm (A i j),← sub_mul] at hz
    exact mul_right_cancel₀ he hz
  simp only [overlap,hh,← Real.exp_sum,← Finset.sum_div,sum_neg_distrib]

theorem charged (g : V → ℝ) (i j : V) :
    comm (M g) (atSite i raiseS * atSite j raiseSᵀ) =
      (g i-g j) • (atSite i raiseS * atSite j raiseSᵀ) := by
  have hp : comm locZ raiseS = raiseS := by
    rw [z_diag,comm]
    simp +decide [raiseS,mul_add,add_mul,sub_mul,mul_sub,E_mul]
    module
  have hn : comm locZ raiseSᵀ = -raiseSᵀ := by
    have hz := congrArg Matrix.transpose hp
    rw [comm,transpose_sub,transpose_mul,transpose_mul,z_trans] at hz
    rw [comm,← neg_sub,hz]
  rw [comm_right,comm_M_local,comm_M_local,hp,hn,lift_neg,smul_mul_assoc,smul_neg,
    mul_neg,mul_smul_comm,sub_smul]
  abel

def spread (F : T → V → ℝ) (η : V → ℝ) (i j : V) :=
  ∑ k, (F k i*η i-F k j*η j)^2

theorem pair_up (F : T → V → ℝ) (η : V → ℝ) (i j : V) :
    wash (read F η) univ (atSite i raiseS * atSite j raiseSᵀ) =
      exp (-spread F η i j/8) • (atSite i raiseS * atSite j raiseSᵀ) := by
  refine damp_entry _ (fun k => F k i*η i-F k j*η j) ?_
  intro k
  rw [read,← diag_M]
  exact charged _ i j

end Readout

end Kondo
