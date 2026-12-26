module

public import Kondo.Slow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {ω : Op V →ₗ[ℝ] ℝ} {U : Matrix V V ℝ} {e : V → ℝ} {d ρ T : ℝ}

/-- The stronger estimate entails a purely free-band smallness test. -/
def slowBudget (J : V → V → ℝ) (U : Matrix V V ℝ) (e : V → ℝ)
    (g u d b ρ : ℝ) (i : V) : ℝ :=
  if ∀ y, bandLoss U e b ρ (3*g/4+u/2) y ≤ 1/10000 then
    mixedMax J g u d (g*(7/16)+u/2) (g*(519/1000)+u/4)
      (bandLoss U e b ρ (g*(7/16)+u/2)) i i
  else mixedMax J g u d (3*g/4+u/2) (g+u/4) (bandLoss U e b ρ (3*g/4+u/2)) i i

theorem FreeEstimate.slow_spin (h : FreeEstimate ω J η g u d b ρ U e)
    (hw : State ω) (hs : Isotropic ω) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hg : 0 ≤ g) (hd : 0 < d) (o : V → ℕ) (f : V → ℝ) :
    dirichlet (H o J g u) ω (M f) ≤ ∑ i, g * (f i)^2 * slowBudget J U e g u d b ρ i := by
  by_cases he : ∀ y, bandLoss U e b ρ (3*g/4+u/2) y ≤ 1/10000
  · simp only [slowBudget,ite_eq_left he]
    exact (h.2 he).slow hw hs hj hp hg hd o f
  · simp only [slowBudget,ite_eq_right he]
    exact h.1.slow hw hs hj hp hg hd o f

theorem ground_slow (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (hb : 0 ≤ b)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e) (ω : Op V →ₗ[ℝ] ℝ)
    (hw : Ground (H o J g u) ω) (f : V → ℝ) :
    dirichlet (H o J g u) ω (M f) ≤ ∑ i, g * (f i)^2 * slowBudget J U e g u d b ρ i := by
  exact (direct_ground o J η g u d b ρ ho hj hp hc hg hu hd hb U e hE ω hw).slow_spin
    hw.1.1 (ground_rotation ho hj hp hc hg hu hw) hj hp hg.le hd o f

theorem grand_slow (o : V → ℕ) (J : V → V → ℝ) (η : V → ℝ) (g u d b ρ T : ℝ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (hd : 0 < d) (ht : 0 < T) (htd : T ≤ d/2)
    (hb : 0 ≤ b) (hbt : 2*b*T ≤ 1) (U : Matrix V V ℝ) (e : V → ℝ)
    (hE : FreeModes J U e) (f : V → ℝ) :
    dirichlet (H o J g u) (gibbs (H o J g u) T false) (M f) ≤
      ∑ i, g * (f i)^2 * slowBudget J U e g u d b ρ i := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  have he := direct_grand o J η g u d b ρ T ho hj hp hg.le hu hd ht.le htd hb hbt U e hE L
  rw [← L.grand_eq ht] at he
  exact he.slow_spin (gibbs_bound o J η g u T ho hj hp hc hg hu ht false).2.1
    (thermal_rotation _ _ _ _ _ _) hj hp hg.le hd o f

end Kondo
