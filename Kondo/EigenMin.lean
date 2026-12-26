module

public import Kondo.AbsMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem min_vector (ha : Aᵀ = A) : ∃ v : Config V → ℝ, v ≠ 0 ∧
    A *ᵥ v = minEnergy A • v := by
  obtain ⟨L⟩ := Levels.exists_of_symm ha
  obtain ⟨i,hi⟩ := L.at_bottom
  let v := L.U.col i
  have hv : v ⬝ᵥ v = 1 := by
    change (L.Uᵀ * L.U) i i = _
    rw [L.left,Matrix.one_apply_eq]
  refine ⟨v,fun h => ?_,?_⟩
  · rw [h,zero_dotProduct] at hv
    exact zero_ne_one hv
  rw [L.eq_min,L.avg_energy,← hi]
  funext x
  change (A * L.U) x i = L.e i * L.U x i
  rw [L.eigen,Matrix.mul_diagonal,mul_comm]

theorem energy_of_eigen {v : Config V → ℝ} (hv : v ≠ 0) (h : A *ᵥ v = a • v) :
    expect v A = a := by
  have hh : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
  rw [expect_apply,h,dotProduct_smul,smul_eq_mul,mul_div_cancel_right₀ _ hh]

theorem sum_min_of_joint (hb : 0 ≤ b) {v : Config V → ℝ} (hv : v ≠ 0)
    (h1 : A *ᵥ v = minEnergy A • v) (h2 : B *ᵥ v = minEnergy B • v) :
    minEnergy (A + b • B) = minEnergy A + b * minEnergy B := by
  obtain ⟨ω,hw,hh⟩ := minEnergy_exists (A + b • B)
  apply le_antisymm
  · have h := minEnergy_le (A + b • B) (expect_state hv)
    rwa [map_add,map_smul,smul_eq_mul,energy_of_eigen hv h1,energy_of_eigen hv h2] at h
  rw [hh,map_add,map_smul,smul_eq_mul]
  exact add_le_add (minEnergy_le A hw) (mul_le_mul_of_nonneg_left (minEnergy_le B hw) hb)

end Kondo
