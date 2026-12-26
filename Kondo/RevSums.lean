module

public import Kondo.RevPrefix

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

theorem index_bounds (hn : 160 ≤ n) (hv : n < N) (hw : 161 < N) :
    1.644 ≤ (n+1:ℝ)*mom N n ∧ (n+1:ℝ)*mom N n ≤ 1.688 := by
  have ht : (160:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hl,hu⟩ := after hn hv hw
  have hh := mom_nn N n
  have h2 : mom N n ≤ 1.656/158 := by nlinarith only [mul_le_mul_of_nonneg_right ht hh,hu]
  constructor <;> linarith only [hh,h2,hl,hu]

theorem step_bounds (hn : 160 ≤ n) (hv : n < N) (hw : 161 < N) :
    2*1.644*wall n ≤ mom N n*wall n + 2*1.644*wall (n+1) ∧
    mom N n*wall n + 2*1.688*wall (n+1) ≤ 2*1.688*wall n := by
  obtain ⟨hl,hu⟩ := index_bounds hn hv hw
  rw [← div_le_iff₀' (by positivity)] at hl
  rw [← le_div_iff₀' (by positivity)] at hu
  have hp := wall_pos n
  have h1 := mul_le_mul_of_nonneg_right hl hp.le
  have h2 := mul_le_mul_of_nonneg_right hu hp.le
  rw [div_mul_eq_mul_div,mul_div_assoc,wall_step] at h1 h2
  constructor <;> linarith only [h1,h2]

theorem sum_bounds (hn : 160 ≤ n) (hv : n ≤ N) (hw : 161 < N) :
    2.68747 ≤ acc N n + 2*1.644*wall n ∧
    acc N n + 2*1.688*wall n ≤ 2.69142 := by
  induction n, hn using Nat.le_induction with
  | base => exact initial_sum hv
  | succ n hn ih =>
    obtain ⟨h1,h2⟩ := step_bounds hn hv hw
    obtain ⟨h3,h4⟩ := ih (by omega)
    rw [show acc N (n+1) = acc N n + mom N n*wall n from sum_range_succ _ _]
    constructor <;> linarith

end Reverse

end Kondo
