module

public import Kondo.Simple

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {A : Op V} {d u a b : ℝ}

theorem symmetry_gap (ha : Aᵀ = A)
    (hQ : totalQ V * A = A * totalQ V)
    (hP : total V plus * A = A * total V plus)
    (hM : (total V plus)ᵀ * A = A * (total V plus)ᵀ)
    (hd : 0 < d) (htrial : expect (vacuum V) A ≤ a)
    (h0 : Away A (vacuum V) (a+3*d/4))
    (h1 : Away (A + b • (totalQ V * totalQ V)) (vacuum V) (a+d))
    (h2 : ∀ q : ℝ, q ≠ 0 → ∀ ρ, Sector ρ q → a + (3*d/4 + u/2)*|q| ≤ ρ A) :
    Insulator A d u := by
  obtain ⟨e, v, hv, he, hmin⟩ := min_eigen A ha
  have hea := (hmin _ (vac_half V).1).trans htrial
  have hg : e < a+3*d/4 := by linarith
  have hq := h0.annihilate hg he hQ (by rw [totalQ_trans, vacuum_total])
  have hp := h0.annihilate hg he hP (minus_vacuum V)
  have hm := h0.annihilate hg he hM (by rw [transpose_transpose, plus_vacuum])
  have hvac := expect_eigen hv he
  have hgr : Ground A (expect v) :=
    ⟨expect_half (unit_nonzero hv) hq, fun ρ h => hvac.trans_le (hmin ρ h.1)⟩
  have hfull (ρ : Op V →ₗ[ℝ] ℝ) (hρ : State ρ) :
      e + 3*d/4 * (1 - ρ (vecMulVec v v)) ≤ ρ A := by
    have hh := (h0.transfer ha hg he hv).state_bound ha he hv hρ
    linarith [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr (hρ.rank_le hv))]
  refine ⟨hd, e, v, hv, he, hq, spin_from_pm hp hm, hgr, ?_, hfull, ?_, ?_⟩
  · intro ρ h
    have hl := h.2 _ hgr.1
    rw [hvac] at hl
    have hor : ρ (vecMulVec v v) = 1 := by
      apply le_antisymm (h.1.1.rank_le hv)
      by_contra! hn
      have hh := hfull ρ h.1.1
      linarith [mul_pos hd (sub_pos.mpr hn)]
    exact h.1.1.pure hv hor
  · intro ρ h
    have ht : (A + b • (totalQ V * totalQ V))ᵀ = A + b • (totalQ V * totalQ V) := by
      rw [transpose_add, transpose_smul, transpose_mul, ha, totalQ_trans]
    have hex : (A + b • (totalQ V * totalQ V)) *ᵥ v = e • v := by
      rw [add_mulVec, smul_mulVec, ← mulVec_mulVec, hq, mulVec_zero, smul_zero, add_zero, he]
    have hh := (h1.transfer ht (show e < a+d by linarith) hex hv).state_bound ht hex hv h.1
    rw [map_add, map_smul, h.2, smul_zero, add_zero] at hh
    linarith [mul_nonneg (sub_nonneg.mpr hea) (sub_nonneg.mpr (h.1.rank_le hv))]
  · intro q hn ρ h
    linarith [h2 q hn ρ h]

end Kondo
