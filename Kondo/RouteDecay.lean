module

public import Kondo.CWalkWeight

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

open CWalk

theorem geo_decay {b : ℝ} (hb : 0 < b) (hs : 0 < s) (hn : 1 ≤ n) :
    baseAt b s ^ n ≤ b / n / s^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ s^2/b by
    linarith [show 0 ≤ s^2/b by positivity]) n
  have he : baseAt b s = (1+s^2/b)⁻¹ := by
    unfold baseAt
    field_simp
    ring
  rw [he,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
  field_simp
  field_simp at ht
  linarith

end Routes

end Kondo
