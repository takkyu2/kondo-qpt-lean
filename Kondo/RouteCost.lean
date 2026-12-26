module

public import Kondo.RoutePay
public import Kondo.RouteLower

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

variable {z : Z}

theorem even_cost (h : CWalk.Size m d) (hz : Inside 12 z) (hl : l ≤ 1000) :
    π/(4*√6)*payE (coefE z) l - 1/10^12 ≤ π * (2*Cubic.kernel m d (loc m 0 z)) := by
  have hm := h.box
  rw [← even_price]
  refine lower h _ _ (even_int _ _) (fun s hs => ?_)
  obtain ⟨ha,hb⟩ := even_bound hs (by omega : m-12+12 ≤ m) (by omega) hz
    (by omega : l ≤ m-12)
  exact ⟨(even_sum z s l).trans ha,(even_sum z s l).trans hb⟩

theorem odd_cost (h : CWalk.Size m d) (hz : Inside 12 z) (hl : l ≤ 1000)
    {a : Axis} (ha : 0 ≤ z a) :
    π/(14*√7)*payO (coefO a z) l - 1/10^12 ≤ π * (2*Cubic.kernel m d (loc m (E a) z)) := by
  have hm := h.box
  rw [← odd_price]
  refine lower h _ _ (odd_int _ _) (fun s hs => ?_)
  obtain ⟨hb,hc⟩ := odd_bound hs (by omega : m-12+12 ≤ m) (by omega) hz
    (by omega : l ≤ m-12) ha
  exact ⟨(odd_sum ha s l).trans hb,(odd_sum ha s l).trans hc⟩

end Routes

end Kondo
