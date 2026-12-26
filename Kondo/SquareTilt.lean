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

def test (η : V → ℝ) (s : ℝ) (x : Config V) := 1 + s*value η x

theorem test_eq (η : V → ℝ) (s : ℝ) :
    diagonal (test η s) = 1 + s • M η := by
  rw [diag_M]
  ext i j
  by_cases h : i=j <;> simp [h,test]

theorem range (hp : ∀ i, η i*η i = 1)
    (hs : 0 ≤ s) (hn : s*(Fintype.card V:ℝ) ≤ 1/10) (x : Config V) :
    0.95 ≤ test η s x ∧ test η s x ≤ 1.05 := by
  have hv := abs_le.mp (value_bound hp x)
  unfold test
  constructor <;> linarith only [hn,mul_le_mul_of_nonneg_left hv.1 hs,
    mul_le_mul_of_nonneg_left hv.2 hs]

theorem test_mass (hw : State ω) (hp : ∀ i, η i*η i = 1)
    (hs : 0 ≤ s) (hn : s*(Fintype.card V:ℝ) ≤ 1/10) :
    ω (diagonal fun x => test η s x^2) ≤ 9/8 := by
  refine (diag_le hw (t := fun _ => 9/8) ?_).trans_eq (diag_const hw _)
  intro x
  obtain ⟨hl,hu⟩ := range hp hs hn x
  nlinarith only [hl,hu]

theorem test_log (hw : State ω) (hp : ∀ i, η i*η i = 1)
    (hs : 0 ≤ s) (hn : s*(Fintype.card V:ℝ) ≤ 1/10) :
    ω (diagonal fun x => test η s x^2 * Real.log (test η s x^2)) -
      (ω (diagonal fun x => test η s x^2)-1) ≤ 3.1*s^2*ω (M η*M η) := by
  have hh (x : Config V) :
      test η s x^2 * Real.log (test η s x^2) - (test η s x^2-1) ≤
        (3.1*s^2) * (value η x*value η x) := by
    obtain ⟨hl,hu⟩ := range hp hs hn x
    have he := Real.log_le_sub_one_of_pos (by linarith : 0 < test η s x)
    rw [Real.log_pow,Nat.cast_ofNat]
    have h₁ := mul_le_mul_of_nonneg_left he (sq_nonneg (test η s x))
    have h₂ := mul_le_mul_of_nonneg_right hu (sq_nonneg (s*value η x))
    unfold test at h₁ h₂ ⊢
    linarith only [h₁,h₂]
  rw [diag_M,diagonal_mul_diagonal,← smul_eq_mul,← map_smul,← diagonal_smul]
  have h := diag_le hw hh
  rw [← diagonal_sub,← diagonal_sub,map_sub,map_sub,diag_const hw] at h
  exact h

end Fluctuation

end Kondo
