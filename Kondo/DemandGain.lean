module

public import Kondo.DemandDiag

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

variable [Nonempty V]
def tilt (η : V → ℝ) (x : Config V) := 1 + (Fintype.card V:ℝ)⁻¹*value η x

theorem tilt_range (hp : ∀ i, η i*η i = 1) (x : Config V) :
    1/2 ≤ tilt η x ∧ tilt η x ≤ 3/2 := by
  have hv := abs_le.mp (value_bound hp x)
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  rw [tilt,← div_eq_inv_mul]
  constructor <;> field_simp <;> linarith only [hv.1,hv.2]

omit [Nonempty V] in
theorem tilt_eq (η : V → ℝ) :
    diagonal (tilt η) = 1 + (Fintype.card V:ℝ)⁻¹ • M η := by
  rw [diag_M]
  ext i j
  by_cases h : i=j <;> simp [h,tilt]

theorem gain (hw : State ω) (hi : Isotropic ω) (hp : ∀ i, η i*η i = 1) :
    (Fintype.card V:ℝ)⁻¹ * ω (M η*M η) ≤ ω (diagonal (tilt η)*M η*diagonal (tilt η)) := by
  have he : ω (M η + (Fintype.card V:ℝ)⁻¹ • (M η*M η)) =
      (Fintype.card V:ℝ)⁻¹ * ω (M η*M η) := by
    rw [map_add,map_smul,iso_zero hi,zero_add,smul_eq_mul]
  rw [← he,diag_M,diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal,
    ← diagonal_smul,diagonal_add]
  apply diag_le hw
  intro x
  have hh := (tilt_range hp x).1
  have hn : 0 < (Fintype.card V:ℝ) := by positivity
  simp only [Pi.smul_apply,smul_eq_mul]
  have hl := mul_nonneg (mul_nonneg (inv_pos.mpr hn).le (sq_nonneg (value η x)))
    (show 0 ≤ tilt η x by linarith only [hh])
  unfold tilt at *
  linarith only [hl]

theorem mass_high (hw : State ω) (hp : ∀ i, η i*η i = 1) :
    ω (diagonal (fun x => tilt η x ^2)) ≤ 3 := by
  refine (diag_le hw (t:=fun _ => 3) ?_).trans_eq (diag_const hw 3)
  intro x
  obtain ⟨ha,hb⟩ := tilt_range hp x
  nlinarith only [ha,hb]

omit [Nonempty V] in
theorem mass_low (hw : State ω) (η : V → ℝ) :
    0 ≤ ω (diagonal (fun x => tilt η x ^2)) := diag_nonneg hw (fun _ => sq_nonneg _)

theorem log_cost (hw : State ω) (hp : ∀ i, η i*η i = 1) :
    ω (diagonal fun x => tilt η x^2 * Real.log (tilt η x^2)) ≤ 4 := by
  refine (diag_le hw (t:=fun _ => 4) ?_).trans_eq (diag_const hw 4)
  intro x
  obtain ⟨ha,hb⟩ := tilt_range hp x
  have he : 0 < tilt η x := by linarith only [ha]
  have ht := Real.log_le_sub_one_of_pos (sq_pos_of_pos he)
  have hh : tilt η x^2 ≤ 2.25 := by nlinarith only [ha,hb]
  have hl : Real.log (tilt η x^2) ≤ 1.25 := by linarith only [hh,ht]
  linarith only [hh,mul_le_mul_of_nonneg_left hl (sq_nonneg (tilt η x))]

end OrderingField

end Kondo
