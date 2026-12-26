module

public import Kondo.Doping

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A : Op V} {ω ρ : Op V →ₗ[ℝ] ℝ}
  {d u p μ : ℝ}

theorem sector_supporting (ha : Aᵀ = A) (hc : totalQ V * A = A * totalQ V)
    (h : ∀ q, ∀ σ, Sector σ q → ω A + p*|q| ≤ σ A)
    (hm : |μ| ≤ p) (hρ : State ρ) : ω A + μ * ρ (totalQ V) ≤ ρ A := by
  have ht : (A - μ • totalQ V)ᵀ = A - μ • totalQ V :=
    by rw [transpose_sub,ha,transpose_smul,totalQ_trans]
  have hs : totalQ V * (A - μ • totalQ V) = (A - μ • totalQ V) * totalQ V := by
    rw [mul_sub,sub_mul,hc,mul_smul_comm,smul_mul_assoc]
  have hh : ω A ≤ ρ (A - μ • totalQ V) := by
    apply hρ.spectral_lower _ ht
    intro e x hx he
    obtain ⟨q,σ,hσ,hE⟩ := eigen_sector hs (unit_nonzero hx) he
    have hq : σ (totalQ V) = q := by simpa [hσ.1.1] using hσ.2 1
    have hμ : μ*q ≤ p*|q| := calc
      _ ≤ |μ*q| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
    rw [map_sub,map_smul,hq,smul_eq_mul] at hE
    linarith [h q σ hσ]
  rw [map_sub,map_smul,smul_eq_mul] at hh
  linarith

theorem bulk_charge (ha : Aᵀ = A) (hc : totalQ V * A = A * totalQ V)
    (hi : Insulator A d u) (h : Ground A ω) (hu : 0 ≤ u)
    (hρ : State ρ) : ω A + (3*d/4+u/2) * |ρ (totalQ V)| ≤ ρ A := by
  obtain ⟨hd,e,v,hv,he,_,_,_,huniq,_,_,hq⟩ := hi
  have hs : ∀ q, ∀ σ, Sector σ q → ω A + (3*d/4+u/2)*|q| ≤ σ A := by
    intro q σ hs
    by_cases hz : q = 0
    · simpa [hz] using h.2 σ (half_iff.mpr (hz ▸ hs))
    rw [huniq ω h,expect_eigen hv he]
    exact hq q hz σ hs
  have hp : 0 ≤ 3*d/4+u/2 := by positivity
  rcases le_total 0 (ρ (totalQ V)) with hr | hr
  · rw [abs_of_nonneg hr]
    exact sector_supporting ha hc hs (abs_of_nonneg hp).le hρ
  rw [abs_of_nonpos hr,mul_neg,← neg_mul]
  exact sector_supporting ha hc hs (by rw [abs_neg,abs_of_nonneg hp]) hρ

/-- Grand-canonical plateau, including competitors with charge fluctuations.
Inside the open interval only the canonical ground state minimizes. -/
theorem charge_plateau (o : V → ℕ) (J : V → V → ℝ) (g u d : ℝ)
    (hs : ∀ i j, J i j = J j i) (hu : 0 ≤ u)
    (hi : Insulator (H o J g u) d u)
    (ω ρ : Op V →ₗ[ℝ] ℝ) (h : Ground (H o J g u) ω) (hρ : State ρ)
    (μ : ℝ) (hm : |μ| < 3*d/4+u/2) :
    let A := H o J g u
    ω A + (3*d/4+u/2)*|ρ (totalQ V)| ≤ ρ A ∧
    (ρ (A - μ • totalQ V) ≤ ω (A - μ • totalQ V) ↔ ρ = ω) := by
  have hb := bulk_charge (H_trans o J g u hs) (charge_H o J g u) hi h hu hρ
  refine ⟨hb,?_,fun he => he ▸ le_rfl⟩
  intro he
  have hQ : ω (totalQ V) = 0 := by simpa using (half_iff.mp h.1).2 1
  rw [map_sub,map_sub,map_smul,map_smul,hQ,smul_eq_mul,smul_eq_mul,mul_zero,sub_zero] at he
  have hr : ρ (totalQ V) = 0 := by
    by_contra hn
    have ht := mul_lt_mul_of_pos_right hm (abs_pos.mpr hn)
    rw [← abs_mul] at ht
    linarith [le_abs_self (μ * ρ (totalQ V))]
  rw [hr,mul_zero,sub_zero] at he
  obtain ⟨hd,e,v,hv,hvA,_,_,_,huniq,hall,_⟩ := hi
  rw [huniq ω h,expect_eigen hv hvA] at he
  rw [huniq ω h]
  apply hρ.pure hv
  apply le_antisymm (hρ.rank_le hv)
  by_contra! hn
  linarith [hall ρ hρ, mul_pos hd (sub_pos.mpr hn)]

end Kondo
