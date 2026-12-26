module

public import Kondo.GullRadius
public import Kondo.GullWeight
public import Kondo.GullSettle
public import Kondo.GullCover

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem apply_cell (hz : Zone y t) (hy : y ≤ 1/4) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hc : cell l h z) (hl : l ≤ y*S) (hu : y*S ≤ h) :
    √r*cost y ≤ main (1-y)+(link (1-y)+tail t)*r := by
  have h1 := settle hz.2.2.1 hy hl hc.2.2.2.2.2
  rw [budget_val] at h1
  have hh := payment (coin_nn _) (coin_nn _) hr hr' h1
  rw [first_val,other_val] at hh
  have he : frac (S-h) ≤ 1-y := by
    have h' : h ≤ S := by have := hc.2.1; omega
    rw [frac,Nat.cast_sub h',sub_div,div_self s_pos.ne']
    exact sub_le_sub_left ((le_div_iff₀ s_pos).mpr hu) _
  exact hh.trans (add_le_add (main_mono (frac_nn _) he)
    (mul_le_mul_of_nonneg_right (add_le_add (link_mono he)
      (wave_bound (cell_wave hz hc hu))) hr))

end Gull

end Kondo
