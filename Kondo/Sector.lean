module

public import Kondo.Quanta

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {ω : Op V →ₗ[ℝ] ℝ} {q : ℝ}

theorem half_iff : Half ω ↔ Sector ω 0 := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro A
    have hc := h.1.cs (totalQ V) A
    rw [totalQ_trans, h.2, zero_mul] at hc
    rw [zero_mul]
    exact sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))
  · intro h
    exact ⟨h.1, by rw [h.2, zero_mul]⟩

theorem expect_sector {v : Config V → ℝ} (hv : v ≠ 0) (he : totalQ V *ᵥ v = q • v) :
    Sector (expect v) q := by
  refine ⟨expect_state hv, ?_⟩
  intro A
  rw [expect_apply, expect_apply, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    totalQ_trans, he, smul_dotProduct, smul_eq_mul, mul_div_assoc]

theorem State.block_nonneg (h : State ω) (I : Pattern V) : 0 ≤ ω (block I) := by
  simpa using h.2.2 (block I)

theorem State.block_sum (h : State ω) : (∑ I, ω (block I)) = 1 := by
  rw [← map_sum, Kondo.block_sum, h.1]

theorem sector_support (h : Sector ω q) (I : Pattern V) (hi : 0 < ω (block I)) :
    |q| ≤ qCount I := by
  have he := block_cap h.1 I
  rw [mul_assoc, h.2, h.2, ← mul_assoc, ← sq] at he
  exact le_of_sq_le_sq (by rw [sq_abs]; exact le_of_mul_le_mul_right he hi) (by positivity)

theorem half_exclude (h : Half ω) (I : Pattern V) (hi : qCount I = 1) : ω (block I) = 0 := by
  rw [← totalQ_single hi, mul_assoc, (half_iff.mp h).2, zero_mul]

theorem cost_neutral {I : Pattern V} (h : I ≠ 0) (hq : qCount I ≠ 1) :
    1 ≤ cost I := by
  have ht := count_pos h
  have hd : 1 ≤ tCount I ∨ 2 ≤ qCount I := by omega
  unfold cost
  rcases hd with hp | hp
  · have : (1:ℝ) ≤ tCount I := by exact_mod_cast hp
    linarith [Nat.cast_nonneg (α := ℝ) (qCount I)]
  · have : (2:ℝ) ≤ qCount I := by exact_mod_cast hp
    linarith [Nat.cast_nonneg (α := ℝ) (tCount I)]

theorem State.block_bound (h : State ω) (A : Op V) (e : ℝ)
    (hb : ∀ I, 0 < ω (block I) → e * ω (block I) ≤ ω (A * block I)) : e ≤ ω A := by
  have he (I : Pattern V) : e * ω (block I) ≤ ω (A * block I) := by
    rcases (h.block_nonneg I).eq_or_lt with hz | hp
    · have hc := h.cs Aᵀ (block I)
      rw [transpose_transpose, block_trans, block_sq, ← hz, mul_zero] at hc
      rw [← hz, mul_zero]
      exact le_of_eq (sq_eq_zero_iff.mp (le_antisymm hc (sq_nonneg _))).symm
    · exact hb I hp
  have hs := sum_le_sum (s := univ) fun I _ => he I
  rw [← Finset.mul_sum, h.block_sum, mul_one, ← map_sum, ← Finset.mul_sum,
    Kondo.block_sum, mul_one] at hs
  exact hs

theorem atomic_gap (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (h : State ω)
    (h0 : ω (block 0) = 0) : 3*g/4 ≤ ω (atomic V g u) := by
  apply h.block_bound
  intro I hi
  have hn : I ≠ 0 := fun he => by subst I; linarith
  rw [atomic_block, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hi.le
  unfold level
  linarith [mul_le_mul_of_nonneg_left (cost_pos hn) hg,
    mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (qCount I))]

theorem atomic_neutral (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (h : Half ω)
    (h0 : ω (block 0) = 0) : g ≤ ω (atomic V g u) := by
  apply h.1.block_bound
  intro I hi
  have hn : I ≠ 0 := fun he => by subst I; linarith
  have hq : qCount I ≠ 1 := fun he => (half_exclude h I he).not_gt hi
  rw [atomic_block, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hi.le
  unfold level
  linarith [mul_le_mul_of_nonneg_left (cost_neutral hn hq) hg,
    mul_nonneg hu (Nat.cast_nonneg (α := ℝ) (qCount I))]

theorem atomic_sector (g u : ℝ) (hg : 0 ≤ g) (hu : 0 ≤ u) (h : Sector ω q) :
    (3*g/4 + u/2) * |q| ≤ ω (atomic V g u) := by
  apply h.1.block_bound
  intro I hi
  rw [atomic_block, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hi.le
  unfold level cost
  linarith [mul_le_mul_of_nonneg_left (sector_support h I hi)
    (by positivity : 0 ≤ 3*g/4+u/2), mul_nonneg hg (Nat.cast_nonneg (α := ℝ) (tCount I))]

end Kondo
