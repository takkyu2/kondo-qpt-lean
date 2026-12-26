module

public import Kondo.LiftGap
public import Kondo.Variance

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V] {C A R : Op V} {v : Config V → ℝ}
  {e g d u : ℝ} {w : Pattern V → ℝ}

def Internal (C : Op V) : Prop :=
  Commute C (totalQ V) ∧ Commute C (total V plus) ∧ Commute C (total V plus)ᵀ

theorem internal_vacuum (h : Internal C) :
    totalQ V *ᵥ (exp C *ᵥ vacuum V) = 0 ∧ SpinZero (exp C *ᵥ vacuum V) := by
  have hd (G : Op V) (hc : Commute C G) (hg : G *ᵥ vacuum V = 0) :
      G *ᵥ (exp C *ᵥ vacuum V) = 0 := by
    rw [mulVec_mulVec, hc.symm.exp_right.eq, ← mulVec_mulVec,hg,mulVec_zero]
  exact ⟨hd _ h.1 (vacuum_total V), spin_from_pm (hd _ h.2.1 (plus_vacuum V))
    (hd _ h.2.2 (minus_vacuum V))⟩

theorem normalized_vacuum (h : Internal C) (hn : exp C *ᵥ vacuum V ≠ 0)
    (he : A *ᵥ (exp C *ᵥ vacuum V) = e • (exp C *ᵥ vacuum V)) :
    ∃ v : Config V → ℝ, v ⬝ᵥ v = 1 ∧ A *ᵥ v = e • v ∧
      totalQ V *ᵥ v = 0 ∧ SpinZero v ∧ ∃ r : ℝ, exp C *ᵥ vacuum V = r • v := by
  let y := exp C *ᵥ vacuum V
  let r := Real.sqrt (y ⬝ᵥ y)
  have hr : 0 < r := Real.sqrt_pos.mpr (self_pos hn)
  obtain ⟨hq,hz⟩ := internal_vacuum h
  refine ⟨r⁻¹ • y, ?_, ?_, ?_, ?_, r, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← sq, inv_pow, show r^2 = y ⬝ᵥ y from Real.sq_sqrt (self_pos hn).le,
      inv_mul_cancel₀ (self_pos hn).ne']
  · rw [mulVec_smul, show A *ᵥ y = _ from he, smul_comm]
  · rw [mulVec_smul, show totalQ V *ᵥ y = _ from hq, smul_zero]
  · exact spin_from_pm (by rw [mulVec_smul, show _ *ᵥ y = _ from hz.1, smul_zero])
      (by rw [mulVec_smul, show _ *ᵥ y = _ from hz.2.1, smul_zero])
  · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem energy_linear (hw : ∀ I, 0 < w I) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (hc : ColumnBound w (g-d) R) (ha : dress C A = e • 1 + atomic V g u + R)
    (ht : Aᵀ = A) (hi : Internal C)
    (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = e • v) (hq : totalQ V *ᵥ v = 0)
    (hp : ∃ r : ℝ, exp C *ᵥ vacuum V = r • v) (q : ℝ)
    (ρ : Op V →ₗ[ℝ] ℝ) (hρ : Sector ρ q) :
    e + (3*d/4 + u/2)*|q| ≤ ρ A := by
  have hl (l : ℝ) (hl : |l| ≤ 3*d/4+u/2) : e ≤ ρ A + l*q := by
    have hq' : ρ (totalQ V) = q := by simpa [hρ.1.1] using hρ.2 1
    have hs := spectral_penalty hw (barrier_linear V hd hl) hc ha ht (hi.1.smul_right l)
      (by rw [transpose_smul,totalQ_trans]) hv he (by rw [smul_mulVec,hq,smul_zero]) hp hρ.1
    simpa only [zero_mul,add_zero,map_add,map_smul,smul_eq_mul,hq'] using hs
  have hnn : 0 ≤ 3*d/4+u/2 := by positivity
  rcases le_total 0 q with hh | hh
  · rw [abs_of_nonneg hh]
    linarith [hl (-(3*d/4+u/2)) (by rw [abs_neg,abs_of_nonneg hnn])]
  · rw [abs_of_nonpos hh]
    linarith [hl (3*d/4+u/2) (abs_of_nonneg hnn).le]

theorem similarity_gap (hw : ∀ I, 0 < w I) (hd : 0 < d) (hu : 0 ≤ u)
    (hc : ColumnBound w (g-d) R) (ha : dress C A = e • 1 + atomic V g u + R)
    (ht : Aᵀ = A) (hi : Internal C) (hn : exp C *ᵥ vacuum V ≠ 0)
    (he : A *ᵥ (exp C *ᵥ vacuum V) = e • (exp C *ᵥ vacuum V)) : Insulator A d u := by
  obtain ⟨v,hv,hE,hQ,hS,hP⟩ := normalized_vacuum hi hn he
  have hall (ρ : Op V →ₗ[ℝ] ℝ) (hρ : State ρ) :
      e + 3*d/4*(1-ρ (vecMulVec v v)) ≤ ρ A := by
    have hh := spectral_penalty hw (barrier_zero V hd.le hu) hc ha ht (Commute.zero_right _)
      (by simp) hv hE (by simp) hP hρ
    simpa using hh
  have hhalf (ρ : Op V →ₗ[ℝ] ℝ) (hρ : Half ρ) :
      e + d*(1-ρ (vecMulVec v v)) ≤ ρ A := by
    have hh := spectral_penalty hw (barrier_neutral V hd.le hu) hc ha ht
      ((hi.1.mul_right hi.1).smul_right (d/4)) (by simp) hv hE
      (by rw [smul_mulVec, ← mulVec_mulVec,hQ,mulVec_zero,smul_zero]) hP hρ.1
    simpa [hρ.2] using hh
  have hgr : Ground A (expect v) := by
    refine ⟨expect_half (unit_nonzero hv) hQ, ?_⟩
    intro ρ hρ
    rw [expect_eigen hv hE]
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg hd.le (sub_nonneg.mpr (hρ.1.rank_le hv)))) (hhalf ρ hρ)
  refine ⟨hd,e,v,hv,hE,hQ,hS,hgr,?_,hall,hhalf,fun q _ ρ hρ =>
    energy_linear hw hd.le hu hc ha ht hi hv hE hQ hP q ρ hρ⟩
  intro ρ hρ
  have hh := hρ.2 _ hgr.1
  rw [expect_eigen hv hE] at hh
  apply hρ.1.1.pure hv
  apply le_antisymm (hρ.1.1.rank_le hv)
  by_contra! hf
  linarith [hhalf ρ hρ.1, mul_pos hd (sub_pos.mpr hf)]

/-- Block column test on a fixed point, including the neutral and charged penalties. -/
theorem kt_gap {o : V → ℕ} {J : V → V → ℝ} {K : Table V}
    (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (hw : ∀ I, 0 < w I)
    (h : Cluster o K) (hi : Internal (totalC K)) (hf : kt o J g u K = K)
    (hc : ColumnBound w (g-d) (residual o (dressed K (kinetic o J)))) :
    Insulator (H o J g u) d u := by
  obtain ⟨hn,he⟩ := kt_eigen ho hg hu h hf
  exact similarity_gap hw hd hu hc (dress_H ho hg hu h hf) (H_trans o J g u hs) hi hn he

end Kondo
