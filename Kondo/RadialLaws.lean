module

public import Kondo.RadialData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Diffusion Trinomial
variable {L : ℕ} {d : ℝ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

def Laws (t y : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y ∧ 0.435*(1-√t) ≤ y ∧ 0.217*(1-t) ≤ y ∧ Zone (√(1-t)) y

theorem Laws.large {t y : ℝ} (h : Laws t y) (ht : 0.008 ≤ √(1-t)) : 0.005 ≤ y := by
  obtain ⟨_,hu,_,_,hy,h0,h1,h2,_,_,_,_,h3⟩ := h
  have hx : 1/20000 ≤ √(1-t) := by linarith
  by_cases hs : √(1-t) ≤ 0.015
  · linarith only [ht,h1 hx hs]
  by_cases hs' : √(1-t) ≤ 0.03
  · linarith only [hs,h2 hx hs']
  by_cases hs'' : √(1-t) ≤ 0.25
  · linarith only [hs',h3 hx hs'']
  have hh := sq_sqrt (sub_nonneg.mpr hu)
  nlinarith only [hy,hh,hs'']

theorem laws (h : Size L d) (he : Joint.Bands (freeK (honeyJ L) d) (walk L) U e τ)
    (i : Honey L) : Laws (τ i) (e i/Infra.count (freeK (honeyJ L) d)) := by
  obtain ⟨hr,_,_,_,_,hd,hd'⟩ := parameters h
  have hv : 400000000000 < L+3 := by
    have hl : (400000000000:ℝ) < (L:ℝ)+3 := by
      linarith only [h.large,mul_le_mul_of_nonneg_left h.cap (by positivity : 0 ≤ (L:ℝ)+3)]
    exact_mod_cast hl
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ)<0.13278) hd
  obtain ⟨ht,ht',hz⟩ := zones h.pos h.cap hv hp hd' hr he i
  have hh := edge_gap (honey_graph L) he hr.sym (nn_floor h) i
  have hi : √(τ i) ≤ 1 := (sqrt_le_left zero_le_one).mpr (by linarith)
  have ha : 0.435*(1-√(τ i)) ≤ e i/Infra.count (freeK (honeyJ L) d) := by
    rw [le_div_iff₀ hp]
    linarith only [hi,hh,mul_le_mul_of_nonneg_right hd' (sub_nonneg.mpr hi)]
  refine ⟨ht,ht',div_nonneg (he.1.pos hr.sym hr.nn i) hp.le,ha,?_,hz⟩
  linarith only [ha,hi,sq_nonneg (1-√(τ i)),sq_sqrt ht]

end Radial

end Kondo
