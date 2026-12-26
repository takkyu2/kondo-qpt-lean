module

public import Kondo.Amp
public import Kondo.Separation

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

structure Floor (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u e : ℝ) : Prop where
  inj : Function.Injective o
  symm : ∀ i j, J i j = J j i
  bp : bipartite J η
  coupling : 0 < g
  rep : 0 ≤ u
  below : ∀ ρ, State ρ → e ≤ ρ (H o J g u)

variable {e : ℝ}

theorem ground_form {A : Op V} (ha : Aᵀ = A)
    (hl : ∀ ρ, State ρ → e ≤ ρ A) : (A-e • (1 : Op V)).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · apply isHermitian_iff_isSymm.mpr
    show (A-e • (1 : Op V))ᵀ = A-e • (1 : Op V)
    rw [transpose_sub,ha,transpose_smul,transpose_one]
  intro v
  by_cases hv : v = 0
  · simp [hv]
  have ht := hl _ (expect_state hv)
  rw [expect_apply,le_div_iff₀ (self_pos hv)] at ht
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul]
  exact sub_nonneg.mpr ht

namespace Floor

variable (F : Floor o J η g u e)
include F

theorem action_zero (X : ArrayM V) :
    action o J g u X - e • X = 0 ↔
      H o J g u *ᵥ join o η X = e • join o η X := by
  rw [sub_eq_zero]
  conv => rhs; rw [← (wave_inj F.bp.1 o).eq_iff]
  rw [wave_H F.inj F.bp,wave_join F.bp.1,map_smul,wave_join F.bp.1]

theorem form (X : ArrayM V) :
    0 ≤ pairM X (action o J g u X - e • X) ∧
    (pairM X (action o J g u X - e • X) = 0 → action o J g u X - e • X = 0) := by
  let v := join o η X
  have he : wave o η v = X := wave_join F.bp.1 o X
  have hi : pairM X (action o J g u X - e • X) =
      v ⬝ᵥ (H o J g u - e • (1 : Op V)) *ᵥ v := by
    rw [← wave_pair F.bp.1 o,sub_mulVec,smul_mulVec,one_mulVec,map_sub,map_smul,
      wave_H F.inj F.bp,he]
  have hp := ground_form (H_trans o J g u F.symm) F.below
  rw [hi]
  refine ⟨real_pos hp v,fun hx => ?_⟩
  have hn := (real_null hp).mp hx
  rw [sub_mulVec,smul_mulVec,one_mulVec,sub_eq_zero] at hn
  exact (F.action_zero X).mpr hn

theorem panels (X : Panels V) :
    0 ≤ pairM X (penalty o J g u e X) ∧
    (pairM X (penalty o J g u e X) = 0 → penalty o J g u e X = 0) := by
  rw [blocks]
  simp only [pane_penalty]
  have hm (p q : Bool) := F.form (pane X p q)
  have hn (p : Bool) := sum_nonneg (s := (univ : Finset Bool)) (fun q _ => (hm p q).1)
  refine ⟨sum_nonneg (fun p _ => hn p),fun hx => panels_ext fun p q => ?_⟩
  rw [pane_penalty]
  have hh := (sum_eq_zero_iff_of_nonneg (fun p _ => hn p)).mp hx p (mem_univ _)
  exact (hm p q).2 ((sum_eq_zero_iff_of_nonneg (fun q _ => (hm p q).1)).mp hh q (mem_univ _))

end Floor

end Fold
end Kondo
