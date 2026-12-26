module

public import Kondo.Existence

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {ω : Op V →ₗ[ℝ] ℝ}

theorem State.totals (h : State ω) :
    (∑ i : V, ω (P i)) + (∑ i : V, ω (Q i)) + (∑ i : V, ω (T i)) = Fintype.card V := by
  simp only [← Finset.sum_add_distrib, h.mass, Finset.sum_const, card_univ, nsmul_eq_mul,
    mul_one]

theorem State.means [Nonempty V] (h : State ω) :
    meanSinglet ω + meanChargeSq ω + meanTriplet ω = 1 := by
  rw [meanSinglet, meanChargeSq, meanTriplet, ← add_div, ← add_div, h.totals,
    div_self (by positivity)]

theorem State.qm (h : State ω) : 0 ≤ meanChargeSq ω :=
  div_nonneg (sum_nonneg fun i _ => h.q i) (by positivity)

theorem State.tm (h : State ω) : 0 ≤ meanTriplet ω :=
  div_nonneg (sum_nonneg fun i _ => h.t i) (by positivity)

theorem State.pm (h : State ω) : 0 ≤ meanSinglet ω :=
  div_nonneg (sum_nonneg fun i _ => h.p i) (by positivity)

theorem State.pm_le [Nonempty V] (h : State ω) : meanSinglet ω ≤ 1 := by
  linarith [h.qm, h.tm, h.means]

variable (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)

/-- Uniform bound on the joint density of charged and triplet sites. -/
theorem ground_budget [Nonempty V] (ho : Function.Injective o)
    (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hz : 27*z ≤ g^2)
    (hω : Ground (H o J g u) ω) :
    13*g^2 * (meanChargeSq ω + meanTriplet ω) +
      (39*g*u/2) * meanChargeSq ω ≤ 27*z * meanSinglet ω := by
  have hu := hω.2 (expect (vacuum V)) (vac_half V)
  rw [vac_energy o J g u ho hj hs] at hu
  have he := energy_bound o J g u z ho hj hs hr hg hz hω.1.1
  have hv := he.trans (show ω (H o J g u) + Fintype.card V * (3*g/4) ≤ 0 by linarith)
  rw [meanChargeSq, meanTriplet, meanSinglet]
  field_simp at hv ⊢
  linarith

/-- Uniform strong-coupling estimate; no translation hypothesis on the state is needed. -/
theorem singlet_weight [Nonempty V] (ho : Function.Injective o)
    (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hu : 0 ≤ u) (hz : 27*z ≤ g^2)
    (hω : Ground (H o J g u) ω) :
    13*g^2 / (13*g^2+27*z) ≤ meanSinglet ω := by
  have hb := ground_budget o J g u z ho hj hs hr hg hz hω
  have h := hω.1.1
  have hn : 0 ≤ 39*g*u/2 * meanChargeSq ω := by have := h.qm; positivity
  have hm : meanChargeSq ω + meanTriplet ω = 1 - meanSinglet ω := by linarith [h.means]
  rw [hm] at hb
  obtain ⟨i⟩ := ‹Nonempty V›
  have hzn := (show 0 ≤ ∑ j, J i j ^ 2 from sum_nonneg fun _ _ => sq_nonneg _).trans (hr i)
  apply (div_le_iff₀ (by positivity : 0 < 13*g^2 + 27*z)).mpr
  linarith

/-- Energy comparison with the independent singlets for every half-filled ground state. -/
theorem strong_energy [Nonempty V] (ho : Function.Injective o)
    (hj : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i)
    (hr : ∀ i, (∑ j, J i j ^ 2) ≤ z) (hg : 0 < g) (hu : 0 ≤ u) (hz : 27*z ≤ g^2)
    (hω : Ground (H o J g u) ω) :
    -(9*z/(13*g)) ≤ ω (H o J g u) / Fintype.card V + 3*g/4 ∧
      ω (H o J g u) / Fintype.card V + 3*g/4 ≤ 0 := by
  have hupp := hω.2 (expect (vacuum V)) (vac_half V)
  rw [vac_energy o J g u ho hj hs] at hupp
  have h := hω.1.1
  have hv := energy_bound o J g u z ho hj hs hr hg hz h
  have nq := sum_nonneg (s := univ) fun i _ => h.q i
  have nt := sum_nonneg (s := univ) fun i _ => h.t i
  have hzn : 0 ≤ z := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans (hr i)
  have hc : 0 < (Fintype.card V : ℝ) := by positivity
  have hp : (∑ i : V, ω (P i)) ≤ Fintype.card V := by linarith [h.totals]
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left hp (show 0 ≤ 9*z/(13*g) by positivity),
      mul_nonneg (show 0 ≤ g/3 by positivity) (add_nonneg nq nt),
      mul_nonneg (show 0 ≤ u/2 by positivity) nq]
  · rw [← le_sub_iff_add_le, div_le_iff₀ hc]
    linarith

end Kondo
