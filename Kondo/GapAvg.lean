module

public import Kondo.ProfileInt
public import Kondo.ArcHyp
public import Kondo.GapBins

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace DOS

open Levels

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {g s r P : ℝ}

variable {N : ℕ} [NeZero N]

open Real

theorem wing_sum (hs : 0 < s) (hv : 4000 ≤ N*s) (hs' : s ≤ 1) :
    2*(wingCost N (N/3) s 0.05 + wingCost N (N/6) s 0.52) ≤
      N*(0.741 + 0.38*log s⁻¹) := by
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL : 3*(↑(N/3):ℝ) ≤ N := by exact_mod_cast (show 3*(N/3) ≤ N by omega)
  have hR : 6*(↑(N/6):ℝ) ≤ N := by exact_mod_cast (show 6*(N/6) ≤ N by omega)
  have h1 : arsinh ((3*(↑(N/3):ℝ)/N)/(0.399*s)) ≤ arsinh (1/(0.399*s)) := by
    rw [arsinh_le_arsinh,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ hn,one_mul]
    exact hL
  have h2 : arsinh ((3*(↑(N/6):ℝ)/N)/(0.399*s)) ≤ arsinh ((1/2)/(0.399*s)) := by
    rw [arsinh_le_arsinh,div_le_div_iff_of_pos_right (by positivity),div_le_iff₀ hn]
    linarith
  have ha := (add_le_add h1 h2).trans (both_arsinh hs hs')
  have hb : 4000 ≤ (N:ℝ) := hv.trans (mul_le_of_le_one_right hn.le hs')
  have hc : 1/s ≤ (N:ℝ)/4000 := by rw [div_le_div_iff₀ hs (by norm_num)]; linarith
  unfold wingCost
  linarith only [mul_le_mul_of_nonneg_left ha hn.le,hL,hR,hb,hc,
    profile_sum hn hs (N/3),profile_sum hn hs (N/6)]

theorem avg_pole (hs : 0 < s) (hv : 4000 ≤ N*s) (hs' : s ≤ 1) :
    (∑ i : ZMod N, 1/gapD s ‖1+root i‖) ≤ N*(0.741 + 0.38*log s⁻¹) :=
  (gap_sum N hs).trans (wing_sum hs hv hs')

end DOS

end Kondo
