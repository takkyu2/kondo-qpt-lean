module

public import Kondo.GullBase
public import Kondo.GullQuad
public import Kondo.GullLine
public import Kondo.GullOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem quad (hl : -3/10 ≤ p) (hu : p ≤ 4/25) :
    cost (1-p)^2 ≤ 4*main p*link p := by
  have hx : -1 ≤ p := by linarith
  have h1 := main_nn hx
  have h2 := link_pos hx
  apply core (by linarith) _ (by positivity)
  rcases le_total p (-7/100) with hh|hh
  · exact quad0 hl hh
  rcases le_total p (9/200) with hh'|hh'
  · exact quad1 hh hh'
  exact quad2 hh' hu

theorem bulk (hl : -1 ≤ p) (hu : p ≤ 3/4) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    √r*cost (1-p) ≤ main p+link p*r := by
  have ha := main_nn hl
  have hb := link_pos hl
  apply payment ha hb hr hr'
  unfold bound
  by_cases hs : p ≤ -3/10
  · rw [silent (by linarith) (by unfold share; norm_num; linarith),zero_pow (by decide : 2 ≠ 0)]
    positivity
  rcases le_total p (4/25) with hx|hx
  · exact (quad (le_of_not_ge hs) hx).trans (le_add_of_nonneg_right (sq_nonneg _))
  rw [max_eq_right (order0 hx hu)]
  have hh := core hu (line0 hx hu) (sq_nonneg _)
  linarith only [hh]

end Gull

end Kondo
