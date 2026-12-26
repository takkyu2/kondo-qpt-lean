module

public import Kondo.FSum
public import Kondo.Finite

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A : Op V} {e d u : ℝ} {v : Config V → ℝ}

theorem ground_fsum (B : Op V) (ha : Aᵀ = A) (hb : Bᵀ = B)
    (he : A *ᵥ v = e • v) :
    v ⬝ᵥ comm B (comm A B) *ᵥ v =
      2 * ((B *ᵥ v) ⬝ᵥ A *ᵥ (B *ᵥ v) - e * ((B *ᵥ v) ⬝ᵥ (B *ᵥ v))) := by
  have h1 (w : Config V → ℝ) : v ⬝ᵥ B *ᵥ w = (B *ᵥ v) ⬝ᵥ w := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hb]
  have h2 (w : Config V → ℝ) : v ⬝ᵥ A *ᵥ w = e * (v ⬝ᵥ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, ha, he, smul_dotProduct, smul_eq_mul]
  simp only [comm, mul_sub, sub_mul, sub_mulVec, ← mulVec_mulVec, dotProduct_sub, he,
    mulVec_smul, dotProduct_smul, smul_eq_mul, h1, h2]
  ring

theorem neutral_test (w : Config V → ℝ)
    (hgap : ∀ ρ, Half ρ → e + d * (1 - ρ (vecMulVec v v)) ≤ ρ A)
    (hq : totalQ V *ᵥ w = 0) (ho : v ⬝ᵥ w = 0) :
    (e+d) * (w ⬝ᵥ w) ≤ w ⬝ᵥ A *ᵥ w := by
  by_cases hn : w = 0
  · simp [hn]
  have hh := hgap _ (expect_half hn hq)
  simp only [expect_apply, outer_apply, ho, zero_smul, dotProduct_zero, zero_div, sub_zero,
    mul_one] at hh
  exact (le_div_iff₀ (self_pos hn)).mp hh

theorem gap_magnetic (o : V → ℕ) (J : V → V → ℝ) (g : ℝ)
    (hs : ∀ i j, J i j = J j i) (hg : 0 ≤ g)
    (hi : Insulator (H o J g u) d u) (f : V → ℝ)
    {ω : Op V →ₗ[ℝ] ℝ} (h : Ground (H o J g u) ω) :
    ω (M f) = 0 ∧ 4*d*ω (M f * M f) ≤ g * ∑ i, f i^2 := by
  obtain ⟨_, e, v, hv, he, hq, hz, _, hu, _, hgap, _⟩ := hi
  have h1 : totalQ V *ᵥ (M f *ᵥ v) = 0 := by
    rw [mulVec_mulVec, M_Q, ← mulVec_mulVec, hq, mulVec_zero]
  have ht := neutral_test _ hgap h1 (hz.moment f)
  have hb := f_sum_bound o J g u f hg (expect_state (unit_nonzero hv))
  rw [expect_apply, hv, div_one, ground_fsum _ (H_trans o J g u hs) (M_trans f) he] at hb
  rw [hu ω h, expect_apply, expect_apply, hz.moment f, zero_div, hv, div_one,
    ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, M_trans]
  exact ⟨rfl, by linarith⟩

theorem gap_magnetic_normalized [Nonempty V] (o : V → ℕ) (J : V → V → ℝ) (g : ℝ)
    (hs : ∀ i j, J i j = J j i) (hg : 0 ≤ g)
    (hi : Insulator (H o J g u) d u) (η : V → ℝ) (hη : ∀ i, η i * η i = 1)
    {ω : Op V →ₗ[ℝ] ℝ} (h : Ground (H o J g u) ω) :
    ω (M η * M η) / (Fintype.card V:ℝ)^2 ≤ g / (4*d*Fintype.card V) := by
  have hm := (gap_magnetic o J g hs hg hi η h).2
  simp only [sq, hη, sum_const, card_univ, nsmul_eq_mul, mul_one] at hm
  have := hi.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- A fully explicit, volume-dependent simultaneous spin, magnetic and charge bound. -/
theorem finite_both [Nonempty V] (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    (ho : Function.Injective o) (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hzr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hu : 0 ≤ u) (hg : 0 < g)
    (hvol : 16*((Fintype.card V:ℝ)+2)*z < 9*g^2) :
    let d := g/2 - 4/3 * loss (g/2) z * ((Fintype.card V:ℝ)-1)
    Insulator (H o J g u) d u ∧
    ∀ f : V → ℝ, ∀ ω, Ground (H o J g u) ω →
      ω (M f) = 0 ∧ 4*d*ω (M f * M f) ≤ g * ∑ i, f i^2 := by
  have hi := sqrt_volume_gap o J g u z ho hj hs hzr hu hg hvol
  exact ⟨hi, fun f _ h => gap_magnetic o J g hs hg.le hi f h⟩

end Kondo
