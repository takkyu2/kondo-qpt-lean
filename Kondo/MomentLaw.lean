module

public import Kondo.NeelTest

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem ground_moment (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p)
    (ω : Op V →ₗ[ℝ] ℝ) (hw : Ground (H o J g u) ω) :
    g^2 * (offMass K / 12 - offMoment K η ω) ≤ (4/3) * (p g - p 0) := by
  have h1 := trial_lower hp.1 K hw.1.1 (ground_rotation ho hj hp hc hg hu hw)
  have h2 := (rkky_ground o J K η g u ho hj hp hc hg hu U e hE p hr ω hw).2
  rw [le_div_iff₀ (by positivity)] at h2
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg g)]

theorem thermal_moment (o : V → ℕ) (J K : V → V → ℝ) (η : V → ℝ)
    (g u T : ℝ) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hg : 0 < g) (hu : 0 ≤ u) (ht : 0 < T)
    (U : Matrix V V ℝ) (e : V → ℝ) (hE : FreeModes J U e)
    (p : ℝ → ℝ) (hr : RateBound J K η g u U e p) (canonical : Bool) :
    g^2 * (offMass K / 12 - offMoment K η (gibbs (H o J g u) T canonical)) ≤
      (4/3) * (p g - p 0) + (2/3) * T * (Fintype.card V * Real.log 8) := by
  have hw := (gibbs_bound o J η g u T ho hj hp hc hg hu ht canonical).2.1
  have h1 := trial_lower hp.1 K hw (thermal_rotation o J g u T canonical)
  have h2 := (rkky_thermal o J K η g u T ho hj hp hc hg hu ht U e hE p hr canonical).2
  linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg g)]

end Kondo
