module

public import Kondo.GullBulk
public import Kondo.GullCell
public import Kondo.RadialLaws

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem pointwise (hz : Zone y t) (hy : -1 ≤ 1-y) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    √r*cost y ≤ main (1-y)+(link (1-y)+tail t)*r := by
  by_cases hu : y < 1/4
  · obtain ⟨_,_,_,hc,hl,h⟩ := covered hz.2.2.1 hu
    exact apply_cell hz hu.le hr hr' hc hl h
  have hh := bulk hy (by linarith) hr hr'
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (tail_pos hz.1)) hr) _)

open Reverse DOS
variable {L : ℕ} {U : Honey L → Honey L → ℝ} {e τ : Honey L → ℝ}

theorem physical (hd : Size L d) (he : Joint.Bands (freeK (honeyJ L) d)
    (Trinomial.walk L) U e τ) (i : Honey L) :
    Zone (e i/Infra.count (freeK (honeyJ L) d)) (τ i) := by
  have hh := Radial.laws hd he i
  refine ⟨hh.1,hh.2.1,hh.2.2.1,Reef.dispersion hd he i,?_⟩
  have hv : 400000000000 < L+3 := by
    have hl : (400000000000:ℝ) < (L:ℝ)+3 := by
      linarith only [hd.large,mul_le_mul_of_nonneg_left hd.cap (by positivity : 0 ≤ (L:ℝ)+3)]
    exact_mod_cast hl
  exact Spring.dispersion hd hv he i (sq_sqrt (sub_nonneg.mpr hh.2.1)).symm

end Gull

end Kondo
