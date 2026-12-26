module

public import Kondo.Admissible

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

open Kondo.Path

variable {U : Matrix V V ℝ} {e : V → ℝ} {s v r : ℝ} {p : ℝ → ℝ}

theorem PathRate.witness (h : PathRate J K η g u U e s v)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hs : 0 ≤ s) (hu : 0 ≤ u) (hE : FreeModes J U e)
    (hr : |r - s^2| ≤ g^2) :
    ∃ ω, State ω ∧
      minEnergy (parabola (H o J 0 u) (total V exchange) (rkky K η) r s) =
      ω (parabola (H o J 0 u) (total V exchange) (rkky K η) r s) ∧
      |ω (total V exchange) - 2*s*ω (rkky K η)| ≤ v := by
  obtain ⟨a,b,ρ,d,m,k,hb,hd,ha,hc,hv⟩ := h
  have h0 : Extra o η ((r - s^2) • rkky K η) a := by
    apply extra_rkky
    intro i
    exact (mul_le_mul_of_nonneg_right hr (cap_at K η i).1).trans (ha i)
  have ht : (H o J s u + (r-s^2) • rkky K η)ᵀ = H o J s u + (r-s^2) • rkky K η := by
    rw [transpose_add,H_trans o J s u hj,h0.sym]
  obtain ⟨L⟩ := Levels.exists_of_symm ht
  have h1 := aux_direct L h0 ho hj hp hs hu hb hd hE hc
  simp only [parabola,H_linear]
  exact ⟨L.equilibrium 0,L.state 0,L.eq_min,
    (L.slope_bound 0 (h0.plus _ _ _) h1 hs hp K).trans hv⟩

def RateBound (J K : V → V → ℝ) (η : V → ℝ) (g u : ℝ)
    (U : Matrix V V ℝ) (e : V → ℝ) (p : ℝ → ℝ) : Prop :=
  Continuous p ∧ ∀ s ∈ Set.Icc 0 g, ∃ v, HasDerivAt p v s ∧ PathRate J K η g u U e s v

theorem RateBound.vary (h : RateBound J K η g u U e p)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hg : 0 < g) (hu : 0 ≤ u) (hE : FreeModes J U e) (hr : r ∈ Set.Icc 0 (g^2)) :
    |minEnergy (parabola (H o J 0 u) (total V exchange) (rkky K η) r g) -
      minEnergy (parabola (H o J 0 u) (total V exchange) (rkky K η) r 0)| ≤
      p g - p 0 := by
  apply variation_bound hg h.1
  intro s hs
  have hr' : |r-s^2| ≤ g^2 := by
    rw [abs_le]
    constructor <;> linarith [hr.1,hr.2,sq_nonneg s,pow_le_pow_left₀ hs.1 hs.2 2]
  obtain ⟨v,hv,h1⟩ := h.2 s hs
  obtain ⟨ω,hω,he,hw⟩ := h1.witness ho hj hp hs.1 hu hE hr'
  exact ⟨ω,hω,he,v,hv,hw⟩

end Kondo
