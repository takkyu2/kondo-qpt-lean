module

public import Kondo.DemandMeasure

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem exchange_step : comm locZ (comm locZ (singlet-tripZero)) = singlet-tripZero := by
  rw [comm,comm,z_diag]
  simp +decide [tripZero,singlet,mul_add,add_mul,sub_mul,mul_sub,E_mul]
  module

theorem spin_step (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ)
    (hp : ∀ i, η i*η i = 1) :
    let Y := M η
    let X := comm Y (comm (H o J g u) Y)
    comm Y (comm Y X) = X := by
  dsimp only
  rw [f_sum,comm_sumR,comm_sumR]
  refine sum_congr rfl fun i _ => ?_
  rw [P,← lift_sub,comm_smulR,comm_smulR,comm_M_local,comm_smulR,comm_M_local,
    exchange_step,smul_smul (η i) (η i),hp,one_smul]

theorem diag_comm (v : Config V → ℝ) (B : Op V) (i j : Config V) :
    comm (diagonal v) B i j = (v i-v j)*B i j := by
  rw [comm,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

theorem energy_step (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ)
    (hp : ∀ i, η i*η i = 1) (i j : Config V) :
    H o J g u i j = 0 ∨ value η i = value η j ∨
      value η i - value η j = 1 ∨ value η i - value η j = -1 := by
  have he := spin_step o J g u hp
  dsimp only at he
  have h := congrArg (fun B : Op V => B i j) he
  simp only [diag_M,diag_comm] at h
  rw [comm,Matrix.sub_apply,mul_diagonal,diagonal_mul] at h
  have hh : (value η i-value η j-1)*(value η i-value η j+1)*(value η i-value η j)^2*
      H o J g u i j = 0 := by linear_combination -h
  rcases mul_eq_zero.mp hh with h₁|h₁
  · rcases mul_eq_zero.mp h₁ with h₂|h₂
    · rcases mul_eq_zero.mp h₂ with h₃|h₃
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      exact Or.inr (Or.inr (Or.inr (by linarith)))
    exact Or.inr (Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h₂)))
  exact Or.inl h₁

end Fluctuation

end Kondo
