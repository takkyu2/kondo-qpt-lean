module

public import Kondo.SquareStep

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

open Real

def spread (s : ℝ) := exp s+exp (-s)-2

theorem spread_bound (hs : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ spread s ∧ spread s ≤ 3*s^2 := by
  have h₁ := add_one_le_exp s
  have h₂ := add_one_le_exp (-s)
  have h₃ := mul_le_mul_of_nonneg_right h₂ (exp_pos s).le
  rw [← Real.exp_add,neg_add_cancel,exp_zero] at h₃
  have he : exp s - 1 ≤ 3*s := by
    linarith only [h₃,mul_le_mul_of_nonneg_right
      ((exp_le_exp.mpr h1).trans (show exp 1 ≤ 3 by linarith [exp_one_lt_d9])) hs]
  have hz : spread s = (exp s-1)*(1-exp (-s)) := by
    unfold spread
    rw [mul_sub,sub_mul (exp s) 1 (exp (-s)),← Real.exp_add,add_neg_cancel,exp_zero]
    ring
  rw [hz]
  have ha : 0 ≤ exp s-1 := by linarith
  have hb : 0 ≤ 1-exp (-s) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  exact ⟨mul_nonneg ha hb,(mul_le_mul he (show 1-exp (-s) ≤ s by linarith)
    hb (by positivity)).trans_eq (by ring)⟩

theorem exp_ratio {x y s a : ℝ} (h : a = 0 ∨ x = y ∨ x-y = 1 ∨ x-y = -1) :
    (exp (s*x) - exp (s*y))^2 * a =
      spread s * exp (s*x) * exp (s*y) * ((x-y)^2 * a) := by
  rcases h with rfl|rfl|h|h
  · ring
  · ring
  · rw [h,show x = y+1 by linarith,mul_add,mul_one,exp_add,spread,exp_neg]
    field_simp
    ring
  rw [h,show y = x+1 by linarith,mul_add,mul_one,exp_add,spread,exp_neg]
  field_simp
  ring

def envelope (η : V → ℝ) (s r : ℝ) (x : Config V) := exp (s*value η x-r/2)

theorem comm_envelope (o : V → ℕ) (J : V → V → ℝ) (g u s r : ℝ)
    (hp : ∀ i, η i*η i = 1) :
    let D := diagonal (envelope η s r)
    let A := H o J g u
    comm D (comm A D) = spread s • (D*comm (M η) (comm A (M η))*D) := by
  intro D A
  ext i j
  unfold D
  simp only [diag_M,Matrix.smul_apply,smul_eq_mul,mul_diagonal,diagonal_mul,comm,
    Matrix.sub_apply]
  unfold envelope A
  simp only [Real.exp_sub]
  linear_combination -(1 / (Real.exp (r/2))^2)*(exp_ratio (s := s) (energy_step o J g u hp i j))

end Fluctuation

end Kondo
