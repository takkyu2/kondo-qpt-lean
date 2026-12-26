module

public import Kondo.Spectrum

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A : Op V} {v w f : Config V → ℝ} {e a : ℝ}

/-- A lower bound on the hyperplane orthogonal to a specified trial vector. -/
def Away (A : Op V) (f : Config V → ℝ) (a : ℝ) : Prop :=
  ∀ v : Config V → ℝ, f ⬝ᵥ v = 0 → a * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v

theorem self_pos {ι : Type} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x :=
  lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem away_vacuum
    (h : ∀ ρ : Op V →ₗ[ℝ] ℝ, State ρ → ρ (block 0) = 0 → a ≤ ρ A) :
    Away A (vacuum V) a := by
  intro v hv
  by_cases he : v = 0
  · simp [he]
  have hs := h (expect v) (expect_state he) (by simp [expect_apply, vacuum_orth.mpr hv])
  exact (le_div_iff₀ (self_pos he)).mp hs

theorem Away.not_eigen (h : Away A f a) (hg : e < a) (he : A *ᵥ v = e • v)
    (ho : f ⬝ᵥ v = 0) : v = 0 := by
  by_contra hn
  have h1 := h v ho
  rw [he, dotProduct_smul, smul_eq_mul] at h1
  exact (not_le.mpr (mul_lt_mul_of_pos_right hg (self_pos hn))) h1

theorem Away.transfer (h : Away A f a) (ha : Aᵀ = A) (hg : e < a)
    (he : A *ᵥ v = e • v) (hv : v ⬝ᵥ v = 1) : Away A v a := by
  have hc : f ⬝ᵥ v ≠ 0 := fun heq => unit_nonzero hv (h.not_eigen hg he heq)
  intro w hw
  let t := (f ⬝ᵥ w) / (f ⬝ᵥ v)
  have hz : f ⬝ᵥ (w - t • v) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]
  have hh := h _ hz
  have hm : v ⬝ᵥ A *ᵥ w = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ha, he, smul_dotProduct, hw, smul_zero]
  have hs : w ⬝ᵥ v = 0 := by rw [dotProduct_comm, hw]
  rw [mulVec_sub, mulVec_smul, he] at hh
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hm, hw, hs, hv, mul_zero, mul_one, sub_zero, zero_sub] at hh
  linarith [mul_nonneg (sub_nonneg.mpr hg.le) (sq_nonneg t)]

theorem outer_apply (v w : Config V → ℝ) :
    vecMulVec v v *ᵥ w = (v ⬝ᵥ w) • v := by
  rw [vecMulVec_mulVec]
  ext x
  simp [mul_comm]

theorem State.quadratic_lower {ω : Op V →ₗ[ℝ] ℝ} (h : State ω) (ha : Aᵀ = A)
    (hl : ∀ v : Config V → ℝ, a * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v) :
    a ≤ ω A := by
  apply h.spectral_lower A ha
  intro b v h1 he
  simpa only [he, dotProduct_smul, smul_eq_mul, h1, mul_one] using hl v

theorem Away.state_bound (h : Away A v a) (ha : Aᵀ = A)
    (he : A *ᵥ v = e • v) (hv : v ⬝ᵥ v = 1)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) :
    e + (a-e) * (1 - ω (vecMulVec v v)) ≤ ω A := by
  have hc : a ≤ ω (A + (a-e) • vecMulVec v v) := by
    apply hω.quadratic_lower (by rw [transpose_add, transpose_smul, ha, transpose_vecMulVec])
    intro w
    let t := v ⬝ᵥ w
    have hz : v ⬝ᵥ (w - t • v) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, hv, smul_eq_mul, mul_one, sub_self]
    have hh := h _ hz
    have hm : v ⬝ᵥ A *ᵥ w = e * t := by
      rw [dotProduct_mulVec, ← mulVec_transpose, ha, he, smul_dotProduct]; rfl
    have hs : w ⬝ᵥ v = t := dotProduct_comm _ _
    rw [mulVec_sub, mulVec_smul, he] at hh
    rw [add_mulVec, smul_mulVec, outer_apply]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hm, hs, hv, mul_one, dotProduct_add, show v ⬝ᵥ w = t by rfl] at hh ⊢
    linarith
  rw [map_add, map_smul, smul_eq_mul] at hc
  linarith

end Kondo
