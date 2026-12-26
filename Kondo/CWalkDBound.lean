module

public import Kondo.CWalkDValue
public import Kondo.CWalkDPoly

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem diag_lower (hd : 0 < d) (hl : l ≤ m) :
    π/(4*√6)*diagValue l - d*(4/3) ≤ π * (2 * Cubic.kernel m d 0) := by
  rw [← diag_integral,← pole_eq]
  exact tails_lower hd (pole_int hd _) (fun _ _ => sq_nonneg _)
    (diag_int l) (fun s hs => (diag_poly hs.1 hl).1.trans (pole_le _ hs.1))
    (fun s hs => (diag_poly (hd.trans hs) hl).1)

theorem diag_upper (hd : 0 < d) (hl : l ≤ m) :
    π * (2 * Cubic.kernel m d 0) ≤ π/(4*√6)*diagValue (2*l) + 2*μ l/d + (4/3)*d := by
  have hf := pole_int hd (0 : Cube m)
  have hc (s : ℝ) (hs : s ∈ Ioc d (2*d)) : pole (0 : Cube m) s ≤ 4/3*d/d := by
    rw [mul_div_cancel_right₀ _ hd.ne']
    exact pole_le _ (hd.trans hs.1)
  have hh := int_upper (B := 2*μ l) hd hf (diag_int (2*l))
    (series_nn μ_pos even_nonneg _) (fun s hs => (diag_poly (hd.trans hs) hl).2)
  rw [diag_integral] at hh
  rw [← pole_eq]
  exact (tails_upper hd hf hc).trans (add_le_add_left hh _)

end CWalk

end Kondo
