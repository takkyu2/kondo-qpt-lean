module

public import Kondo.Zero
public import Kondo.Separation

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {v : Config V → ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem rank_sandwich (v : Config V → ℝ) (B : Op V) :
    vecMulVec v v * B * vecMulVec v v =
      (v ⬝ᵥ B *ᵥ v) • vecMulVec v v := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, dotProduct_mulVec]
  ext x y
  simp

theorem State.support {B : Op V} (h : State ω) (ht : Bᵀ = B)
    (hb : B * B = B) (hw : ω B = 1) (A : Op V) : ω (B * A) = ω A := by
  have he := h.cs (1-B) A
  rw [transpose_sub, transpose_one, ht, sub_mul, one_mul, sub_mul, one_mul, mul_sub,
    mul_one, hb, sub_self, sub_zero, map_sub, map_sub, h.1, hw, sub_self, zero_mul] at he
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _)))).symm

theorem State.pure (h : State ω) (hv : v ⬝ᵥ v = 1) (hw : ω (vecMulVec v v) = 1) :
    ω = expect v := by
  have h1 := h.support (transpose_vecMulVec v v) (self_square hv) hw
  have h2 (A : Op V) : ω (A * vecMulVec v v) = ω A := by
    rw [← h.2.1, transpose_mul, transpose_vecMulVec, h1, h.2.1]
  ext A
  rw [← h1 A, ← h2, rank_sandwich, map_smul, smul_eq_mul, hw, mul_one,
    expect_apply, hv, div_one]

theorem State.rank_le (h : State ω) (hv : v ⬝ᵥ v = 1) :
    ω (vecMulVec v v) ≤ 1 := by
  have hs := h.2.2 (1 - vecMulVec v v)
  rw [transpose_sub, transpose_one, transpose_vecMulVec, sub_mul, one_mul, mul_sub,
    mul_one, self_square hv, sub_self, sub_zero, map_sub, h.1] at hs
  linarith

theorem expect_eigen {A : Op V} {e : ℝ} (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = e • v) :
    expect v A = e := by
  rw [expect_apply, he, dotProduct_smul, smul_eq_mul, hv, mul_one, div_one]

theorem Away.annihilate {A B : Op V} {v : Config V → ℝ} {e a : ℝ}
    (h : Away A (vacuum V) a) (hg : e < a) (he : A *ᵥ v = e • v)
    (hc : B * A = A * B) (hb : Bᵀ *ᵥ vacuum V = 0) : B *ᵥ v = 0 := by
  apply h.not_eigen hg
  · rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, he, mulVec_smul]
  · rw [dotProduct_mulVec, ← mulVec_transpose, hb, zero_dotProduct]

end Kondo
