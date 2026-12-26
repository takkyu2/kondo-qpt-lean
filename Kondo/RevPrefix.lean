module

public import Kondo.RevNumeral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

set_option maxRecDepth 4000 in
theorem integers :
    2540938 * 36^160 ≤ part 160 * 1000000 ∧ part 160 * 1000000 ≤ 2540939 * 36^160 ∧
    44568 * 4^160 ≤ cb 160 * 1000000 ∧ cb 160 * 1000000 ≤ 44569 * 4^160 := by
  decide +kernel

theorem initial_sum (hv : 160 ≤ N) :
    2.68747 ≤ acc N 160 + 2*1.644*wall 160 ∧
    acc N 160 + 2*1.688*wall 160 ≤ 2.69142 := by
  have hs : (2540938:ℝ) * 36^160 ≤ part 160 * (1000000:ℝ) ∧
      (part 160:ℝ) * 1000000 ≤ 2540939 * 36^160 ∧
      (44568:ℝ) * 4^160 ≤ cb 160 * (1000000:ℝ) ∧
      (cb 160:ℝ) * 1000000 ≤ 44569 * 4^160 := by exact_mod_cast integers
  rw [part_eq le_rfl hv,wall_formula]
  generalize part 160 = a at *
  generalize cb 160 = b at *
  obtain ⟨h1,h2,h3,h4⟩ := hs
  norm_num
  constructor <;> linarith

end Reverse

end Kondo
