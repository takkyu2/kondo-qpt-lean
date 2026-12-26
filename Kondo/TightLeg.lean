module

public import Kondo.EndBudget

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Levels DOS

variable {T R : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

variable {C z r a D : ℝ}

theorem MixedControl.larger (h : MixedControl ω o R) (hr : R ≤ C) : MixedControl ω o C :=
  ⟨h.1,h.2.1,fun j t i l => (h.2.2 j t i l).trans hr⟩

def Slab.FeeBound (r z C D : ℝ) :=
  ∀ g a, 0 < g → 0 ≤ a → a ≤ 1/256 → a*r < 1 ∧ Slab.mixFee a r z g 0 (C*g) ≤ D*g*a^2

theorem Slab.bound_fee {w v : ℝ} (h0 : 0 ≤ C) (hr : r < 256) (hz : z < 512)
    (ht : ∀ a : ℝ, 0 ≤ a → a ≤ 1/256 → 2*r - a*r^2 ≤ w*(1-a*r)^2)
    (hu : ∀ a : ℝ, 0 ≤ a → a ≤ 1/256 → (z/2)^2 ≤ v*(1-a*(z/2)))
    (hv : 3*w/8+C*v ≤ D) : FeeBound r z C D := by
  intro g a hg ha hx
  have hp : a*r < 1 := by
    rcases ha.eq_or_lt with he|he
    · simp [← he]
    linarith [mul_lt_mul_of_pos_left hr he]
  have hq : a*(z/2) < 1 := by
    rcases ha.eq_or_lt with he|he
    · simp [← he]
    linarith [mul_lt_mul_of_pos_left hz he]
  have he : 1/(1-a*r)^2-1 ≤ w*a := by
    rw [sub_le_iff_le_add,div_le_iff₀ (pow_pos (sub_pos.mpr hp) _)]
    linarith only [mul_le_mul_of_nonneg_left (ht a ha hx) ha]
  have hf : (a*(z/2))^2/(1-a*(z/2)) ≤ v*a^2 := by
    rw [div_le_iff₀ (sub_pos.mpr hq)]
    linarith only [mul_le_mul_of_nonneg_left (hu a ha hx) (sq_nonneg a)]
  refine ⟨hp,?_⟩
  unfold mixFee tailFee
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ a*g by positivity),
    mul_le_mul_of_nonneg_left hf (show 0 ≤ C*g by positivity),
    mul_le_mul_of_nonneg_right hv (show 0 ≤ g*a^2 by positivity)]

theorem Slab.honey_fee : FeeBound 7 3 0.085 5.83 := by
  apply bound_fee (w := 15) (v := 2.3) (by norm_num) (by norm_num) (by norm_num)
  · intro a _ h
    linarith only [h,sq_nonneg a]
  · intro a _ h
    linarith only [h]
  norm_num

theorem Slab.cube_fee : FeeBound 13 6 0.094 11.6 := by
  apply bound_fee (w := 28.5) (v := 9.2) (by norm_num) (by norm_num) (by norm_num)
  · intro a _ h
    linarith only [h,sq_nonneg a]
  · intro a _ h
    linarith only [h]
  norm_num

end Kondo
