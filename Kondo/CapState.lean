module

public import Kondo.Cap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem Cap.state (ha : Cap A a) {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) :
    ω (Aᵀ * A) ≤ a^2 := by
  have hl (x : Config V → ℝ) : -(a^2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (-(Aᵀ * A)) *ᵥ x := by
    rw [neg_mulVec,dotProduct_neg,neg_mul,neg_le_neg_iff,← Cap.gram,dot_sq,← mul_pow]
    exact pow_le_pow_left₀ (nonneg _) (ha.2 x) _
  have hh := h.quadratic_lower (by simp) hl
  rwa [map_neg,neg_le_neg_iff] at hh

theorem Cap.mean (ha : Cap A a) {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) : |ω A| ≤ a := by
  have hs := h.cs 1 A
  rw [transpose_one,one_mul,one_mul,h.1,one_mul] at hs
  apply le_of_sq_le_sq _ ha.1
  rw [sq_abs]
  exact hs.trans (ha.state h)

theorem cap_z (i : V) : Cap (atSite i locZ) (1/2) := by
  refine ⟨by norm_num,fun x => ?_⟩
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (nonneg _))
  rw [Cap.gram,lift_transpose,z_trans,← lift_mul,z_square,lift_smul,lift_one,
    smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul,dot_sq]
  exact le_of_eq (by ring)

theorem car_spin : raiseS * raiseSᵀ + raiseSᵀ * raiseS = 1 := by
  rw [identity8]
  simp +decide [raiseS,transpose_add,mul_add,add_mul,E_mul]
  abel

theorem cap_up (i : V) : Cap (atSite i raiseS) 1 := by
  apply Cap.car
  rw [lift_transpose,← lift_mul,← lift_mul,← lift_add,car_spin,lift_one]

theorem cap_down (i : V) : Cap (atSite i raiseSᵀ) 1 := by
  apply Cap.car
  rw [lift_transpose,transpose_transpose,← lift_mul,← lift_mul,← lift_add,add_comm,
    car_spin,lift_one]

end Kondo
