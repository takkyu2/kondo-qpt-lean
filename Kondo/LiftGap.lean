module

public import Kondo.Quotient

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V] {A C D R : Op V} {e g d u a t : ℝ}
    {v x : Config V → ℝ}

theorem vec_quotient {w : Pattern V → ℝ} (hw : ∀ I, 0 < w I)
    (h : Barrier D d u a) (hc : ColumnBound w (g-d) R)
    (he : (atomic V g u + D + R) *ᵥ x = t • x) (ht : t < a) :
    ∃ b : ℝ, x = b • vacuum V := by
  let X := vecMulVec x (vacuum V)
  have hX : (atomic V g u + D + R) * X = t • X := rank_eigen' he _
  have hr : X * block 0 = X := by
    rw [show X = vecMulVec x (vacuum V) by rfl, vecMulVec_mul, ← mulVec_transpose,
      block_trans, vacuum_fix]
  have hb := quotient_bound w hw h hc hX ht hr
  change block 0 * vecMulVec x (vacuum V) = vecMulVec x (vacuum V) at hb
  rw [mul_vecMulVec, vacuum_col] at hb
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (vacuum_ne V)
  refine ⟨((1/2:ℝ)^Fintype.card V)*(vacuum V ⬝ᵥ x), ?_⟩
  funext j
  exact mul_right_cancel₀ hi (congrArg (fun M : Op V => M j i) hb.symm)
where
  rank_eigen' {B : Op V} (h : B *ᵥ x = t • x) (y : Config V → ℝ) :
      B * vecMulVec x y = t • vecMulVec x y := by rw [mul_vecMulVec,h,smul_vecMulVec]

theorem parallel_low {w : Pattern V → ℝ} (hw : ∀ I, 0 < w I)
    (h : Barrier D d u a) (hc : ColumnBound w (g-d) R)
    (ha : dress C A = e • 1 + atomic V g u + R)
    (hd : Commute C D)
    (he : (A+D) *ᵥ x = t • x) (ht : t < e+a) :
    ∃ b : ℝ, x = b • (exp C *ᵥ vacuum V) := by
  have hh : (atomic V g u + D + R) *ᵥ (exp (-C) *ᵥ x) = (t-e) • (exp (-C) *ᵥ x) := by
    have hm : atomic V g u + D + R = dress C (A+D) - e • 1 := by
      rw [dress_add, ha, dress_fixed hd]
      abel
    rw [hm, sub_mulVec, dress, mulVec_mulVec, mul_assoc _ (exp C), exp_cancel', mul_one,
      ← mulVec_mulVec, he, mulVec_smul, smul_mulVec, one_mulVec, sub_smul]
  obtain ⟨b, hb⟩ := vec_quotient hw h hc hh (by linarith)
  have hx := congrArg (fun v => exp C *ᵥ v) hb
  rw [mulVec_mulVec, exp_cancel', one_mulVec, mulVec_smul] at hx
  exact ⟨b,hx⟩

theorem State.gap_lower (ha : Aᵀ = A)
    (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = e • v)
    (h : ∀ t : ℝ, ∀ x : Config V → ℝ, A *ᵥ x = t • x → t < e+a → ∃ b : ℝ, x = b • v)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) :
    e + a * (1 - ω (vecMulVec v v)) ≤ ω A := by
  have ht : e+a ≤ ω (A + a • vecMulVec v v) := by
    apply hω.spectral_lower _ (by rw [transpose_add, ha, transpose_smul, transpose_vecMulVec])
    intro t x hx hx'
    by_contra! hl
    have ho : v ⬝ᵥ x = 0 := by
      have hz := congrArg (fun w => v ⬝ᵥ w) hx'
      have hd : v ⬝ᵥ A *ᵥ x = e * (v ⬝ᵥ x) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, ha, he, smul_dotProduct, smul_eq_mul]
      rw [add_mulVec, smul_mulVec, outer_apply, dotProduct_add, hd, dotProduct_smul,
        dotProduct_smul, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hz
      exact (mul_eq_zero.mp (show (e+a-t)*(v ⬝ᵥ x)=0 by linarith)).resolve_left
        (sub_pos.mpr hl).ne'
    rw [add_mulVec, smul_mulVec, outer_apply, ho, zero_smul, smul_zero, add_zero] at hx'
    obtain ⟨b,rfl⟩ := h t x hx' hl
    rw [dotProduct_smul,hv,smul_eq_mul,mul_one] at ho
    subst b; simp at hx
  rw [map_add, map_smul, smul_eq_mul] at ht
  linarith

theorem spectral_penalty {w : Pattern V → ℝ} (hw : ∀ I, 0 < w I)
    (h : Barrier D d u a) (hc : ColumnBound w (g-d) R)
    (ha : dress C A = e • 1 + atomic V g u + R)
    (ht : Aᵀ = A) (hd : Commute C D) (hd' : Dᵀ = D)
    (hv : v ⬝ᵥ v = 1) (he : A *ᵥ v = e • v) (h0 : D *ᵥ v = 0)
    (hp : ∃ r : ℝ, exp C *ᵥ vacuum V = r • v)
    {ω : Op V →ₗ[ℝ] ℝ} (hω : State ω) :
    e + a * (1 - ω (vecMulVec v v)) ≤ ω (A+D) := by
  apply hω.gap_lower (by rw [transpose_add,ht,hd']) hv (by rw [add_mulVec,he,h0,add_zero])
  intro t x hx hlt
  obtain ⟨b,hb⟩ := parallel_low hw h hc ha hd hx hlt
  obtain ⟨r,hr⟩ := hp
  exact ⟨b*r, by rw [hb,hr,smul_smul]⟩

end Kondo
