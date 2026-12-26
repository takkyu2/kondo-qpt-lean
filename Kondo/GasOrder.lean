module

public import Kondo.GasEigen

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

/-- The real quadratic form order. -/
def Below (M P : Op V) := ∀ v, v ⬝ᵥ M *ᵥ v ≤ v ⬝ᵥ P *ᵥ v

theorem Below.trans (h : Below M P) (g : Below P D) : Below M D :=
  fun v => (h v).trans (g v)

theorem Below.add (h : Below M P) {X : Op V} (g : Below X D) :
    Below (M + X) (P + D) := by
  intro v
  rw [add_mulVec,add_mulVec,dotProduct_add,dotProduct_add]
  exact add_le_add (h v) (g v)

theorem Below.scale (h : Below M P) (ha : 0 ≤ a) : Below (a • M) (a • P) := by
  intro v
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (h v) ha

theorem Below.congr (h : Below M P) (Y : Op V) : Below (Yᵀ * M * Y) (Yᵀ * P * Y) := by
  intro v
  simp only [← mulVec_mulVec,Matrix.dotProduct_mulVec v Yᵀ,← Matrix.mulVec_transpose,
    transpose_transpose]
  exact h _

theorem below_of_states (h : ∀ ω, State ω → ω M ≤ ω P) : Below M P := by
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have he := h _ (expect_state hv)
  rw [expect_apply,expect_apply] at he
  exact (div_le_div_iff_of_pos_right (self_pos hv)).mp he

theorem Below.states (h : Below M P) (hM : Mᵀ = M) (hP : Pᵀ = P)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) : ω M ≤ ω P := by
  have hs : (P-M)ᵀ = P-M := by simp [hP,hM]
  obtain ⟨v,hv,he⟩ := min_vector hs
  have hg := minEnergy_le (P-M) hω
  rw [map_sub,← energy_of_eigen hv he,expect_apply,sub_mulVec,dotProduct_sub] at hg
  exact sub_nonneg.mp ((div_nonneg (sub_nonneg.mpr (h _)) (self_pos hv).le).trans hg)

end Polymer

end Kondo
