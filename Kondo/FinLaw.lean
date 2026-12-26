module

public import Kondo.TwoPoint

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V]

/-- Simplicity and strict signs in a single box. The gap and the
magnitudes of the correlations may depend on that box. -/
def FiniteLaw (A : Op V) (η : V → ℝ) : Prop :=
  (∃ d, Insulator A d 0) ∧
    ∀ ω, Ground A ω →
    (∀ ρ, State ρ → ω A ≤ ρ A ∧ (ρ A = ω A → ρ = ω)) ∧
    ∀ i j, 0 < η i * η j * zz ω i j ∧
      η i * η j * ω (atSite i locZ * atSite j elZ) < 0 ∧
      0 < η i * η j * ω (atSite i elZ * atSite j elZ)

theorem Insulator.winner {A : Op V} {d u : ℝ} (h : Insulator A d u)
    {ω : Op V →ₗ[ℝ] ℝ} (hw : Ground A ω) (ρ : Op V →ₗ[ℝ] ℝ) (hr : State ρ) :
    ω A ≤ ρ A ∧ (ρ A = ω A → ρ = ω) := by
  obtain ⟨hd,e,v,hv,he,_,_,_,hu,hg,_⟩ := h
  rw [hu ω hw,expect_eigen hv he]
  have hn := hr.rank_le hv
  have hp : 0 < 3*d/4 := by positivity
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hp.le (sub_nonneg.mpr hn))).trans (hg ρ hr)
  intro hh
  apply hr.pure hv
  apply le_antisymm hn
  by_contra! hf
  linarith [hg ρ hr,mul_pos hp (sub_pos.mpr hf)]

namespace Fold

variable {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {g u e : ℝ}
  {v : Config V → ℝ}

theorem PureSpin.ground (G : PureSpin o J η g u e v) :
    Ground (H o J g u) (expect v) := by
  refine ⟨expect_half G.alive (G.low.half G.eig),?_⟩
  intro ρ h
  rw [expect_apply,G.eig,dotProduct_smul,smul_eq_mul, mul_div_cancel_right₀ _ (self_pos G.alive).ne']
  exact G.low.below _ h.1

theorem Floor.law (F : Floor o J η g u e) (hc : ∀ i j, Reach J i j) (hv : v ⬝ᵥ v = 1)
    (he : H o J g u *ᵥ v = e • v) : FiniteLaw (H o J g u) η := by
  obtain ⟨d,hg⟩ := F.separation hc hv he
  refine ⟨⟨d,hg⟩,fun ω hw => ⟨hg.winner hw,?_⟩⟩
  have hm := mid_of_zero o η (F.singlet hc he).2.2
  have hn : pole o η v ≠ 0 := fun h => unit_nonzero hv (F.centered_unique hc he hm h)
  obtain ⟨w,hw',_,hp,hz⟩ := F.witness he hm hn
  have G : PureSpin o J η g u e w := ⟨F,hc,hw',hp,hz⟩
  obtain ⟨_,_,_,_,_,_,_,_,hu,_⟩ := hg
  rw [(hu ω hw).trans (hu _ G.ground).symm]
  exact G.signs

end Fold

theorem bipartite_finite (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u : ℝ)
    (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i) (hb : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) : FiniteLaw (H o J g u) η := by
  obtain ⟨e,v,hv,he,hl⟩ := min_eigen _ (H_trans o J g u hs)
  have F : Fold.Floor o J η g u e := ⟨ho,hs,hb,hg,hu,hl⟩
  exact F.law hc hv he

end Kondo
