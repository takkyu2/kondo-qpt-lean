module

public import Kondo.RouteInt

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

open CWalk MeasureTheory Set

theorem lower (h : Size m d) (y : Cube m) (f : ℝ → ℝ) (hi : IntegrableOn f (Ioi 0))
    (he : ∀ s, 0 < s → f s ≤ 16 ∧ f s ≤ pole y s + (84/(m-12:ℕ))/s^2) :
    (∫ s in Ioi 0, f s) - 1/10^12 ≤ π * (2 * Cubic.kernel m d y) := by
  have hm : 24 ≤ m := by have := h.box; omega
  have hp : 0 < ((m-12:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < m-12)
  have hc : 84/((m-12:ℕ):ℝ)/d ≤ 1/10^15 := by
    rw [div_div,div_le_iff₀ (mul_pos hp h.pos)]
    have hh : (m:ℝ) ≤ 2*((m-12:ℕ):ℝ) := by exact_mod_cast (by omega : m ≤ 2*(m-12))
    linarith only [h.large,mul_le_mul_of_nonneg_right hh h.pos.le]
  have hb := int_lower h.pos (pole_int h.pos y) (fun _ _ => sq_nonneg _) hi
    (fun s hs => (he s hs.1).1) (fun s hs => (he s (h.pos.trans hs)).2)
  rw [← pole_eq]
  linarith only [hb,hc,h.small]

end Routes

end Kondo
