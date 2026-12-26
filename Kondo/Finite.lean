module

public import Kondo.Cert
public import Kondo.Shift

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] [Nonempty V]
    {ω : Op V →ₗ[ℝ] ℝ} {q g u r z d : ℝ}

omit [Nonempty V] in
theorem Sector.vac_zero (h : Sector ω q) (hn : q ≠ 0) : ω (block 0) = 0 := by
  rcases (h.1.block_nonneg 0).eq_or_lt with hz | hp
  · exact hz.symm
  · have he := sector_support h _ hp
    rw [qCount_zero, Nat.cast_zero] at he
    exact False.elim ((abs_pos.mpr hn).not_ge he)

omit [Nonempty V] in
theorem Sector.cost (h : Sector ω q) (hn : q ≠ 0) {c : ℝ}
    (hc : 0 ≤ c) (hu : 0 ≤ u) (hd : 0 ≤ d) :
    c + (3*d/4+u/2) * |q| ≤ ω (atomic V (d+4*c/3) u) := by
  apply h.1.block_bound
  intro I hi
  rw [atomic_block, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hi.le
  have hq := sector_support h I hi
  have hj : (1:ℝ) ≤ qCount I := by
    have hp := (abs_pos.mpr hn).trans_le hq
    have hd' : 0 < qCount I := by exact_mod_cast hp
    exact_mod_cast hd'
  unfold level Kondo.cost
  linarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 3*d/4+u/2 by positivity),
    mul_le_mul_of_nonneg_left hj hc,
    mul_nonneg (show 0 ≤ d+4*c/3 by positivity) (Nat.cast_nonneg (α := ℝ) (tCount I))]

theorem expense_nonneg (hr : 0 < r) (hz : 0 ≤ z) (hc : 4*z < 3*r^2) :
    0 ≤ loss r z * ((Fintype.card V:ℝ)-1) := by
  have hn : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  exact mul_nonneg (loss_nonneg hr hz hc) (sub_nonneg.mpr hn)

/-- A finite-volume estimate, with an explicit extensive error term. -/
theorem finite_separation (o : V → ℕ) (J : V → V → ℝ) (g u z r : ℝ)
    (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hs : ∀ i j, J i j = J j i) (hzr : ∀ i, (∑ j, J i j ^ 2) ≤ z)
    (hu : 0 ≤ u) (hr : 0 < r) (hc : 4*z < 3*r^2)
    (hd : 0 < g-r - 4/3 * loss r z * ((Fintype.card V:ℝ)-1)) :
    Insulator (H o J g u) (g-r - 4/3 * loss r z * ((Fintype.card V:ℝ)-1)) u := by
  have hz : 0 ≤ z := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans (hzr i)
  let c := loss r z * ((Fintype.card V:ℝ)-1)
  have hc0 : 0 ≤ c := expense_nonneg hr hz hc
  have hg : 0 ≤ g-r := by unfold c at hc0; linarith
  let a := -(Fintype.card V:ℝ)*(3*g/4)
  have hL (ρ : Op V →ₗ[ℝ] ℝ) (hw : State ρ) (hv : ρ (block 0) = 0) :
      a + ρ (atomic V (g-r) u) - c ≤ ρ (H o J g u) := by
    have he := retention o J r z g u ho hj hs hzr hr hc hw
    have ht := mul_le_mul_of_nonneg_left (hw.P_orth hv) (loss_nonneg hr hz hc)
    unfold a c
    linarith
  apply symmetry_gap (a := a) (b := (g-r)/4) (H_trans o J g u hs)
    (charge_H o J g u) (plus_H o J g u) (minus_H o J g u hs) hd
    (vac_energy o J g u ho hj hs).le
  · apply away_vacuum
    intro ρ hw hv
    have hw' := hL ρ hw hv
    unfold c at hw'
    linarith [atomic_gap (g-r) u hg hu hw hv]
  · apply away_vacuum
    intro ρ hw hv
    rw [map_add, map_smul, smul_eq_mul]
    have hw' := hL ρ hw hv
    unfold c at hw' hc0
    linarith [atomic_penalty (g-r) u hg hu hw hv]
  · intro q hn ρ hw
    have hw' := hL ρ hw.1 (hw.vac_zero hn)
    have ht := hw.cost hn hc0 hu hd.le
    rw [show g-r - 4/3 * loss r z * ((Fintype.card V:ℝ)-1) + 4*c/3 = g-r by
      unfold c; ring] at ht
    linarith

theorem loss_scale {n : ℝ} (hg : 0 < g) (hz : 0 ≤ z) (hn : 1 ≤ n)
    (hs : 16*(n+2)*z < 9*g^2) :
    4*z < 3*(g/2)^2 ∧ 0 < g-g/2 - 4/3 * loss (g/2) z * (n-1) := by
  have hc : 4*z < 3*(g/2)^2 := by nlinarith
  refine ⟨hc, ?_⟩
  unfold loss
  have hh : 0 < 3*(g/2)^2-4*z := by linarith
  rw [sub_pos]
  have hy : 0 < 3*g^2 - 4*z*2^2 := by linarith
  field_simp
  linarith

/-- Physical nonzero hopping, including sectors of arbitrary charge. The displayed
condition scales as the square root of the volume. -/
theorem sqrt_volume_gap (o : V → ℕ) (J : V → V → ℝ) (g u z : ℝ)
    (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hs : ∀ i j, J i j = J j i) (hzr : ∀ i, (∑ j, J i j ^ 2) ≤ z)
    (hu : 0 ≤ u) (hg : 0 < g) (hvol : 16*((Fintype.card V:ℝ)+2)*z < 9*g^2) :
    Insulator (H o J g u) (g/2 - 4/3 * loss (g/2) z * ((Fintype.card V:ℝ)-1)) u := by
  have hz : 0 ≤ z := by
    obtain ⟨i⟩ := ‹Nonempty V›
    exact (sum_nonneg fun _ _ => sq_nonneg _).trans (hzr i)
  have hn : (1:ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  obtain ⟨hc, hd⟩ := loss_scale hg hz hn hvol
  have he := finite_separation o J g u z (g/2) ho hj hs hzr hu (by positivity) hc hd
  rwa [show g-g/2 = g/2 by ring] at he

end Kondo
