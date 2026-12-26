module

public import Kondo.CWalkDBound
public import Kondo.CWalkFilter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem Size.diagonal (h : Size m d) :
    0.054012 ≤ kernel m d 0 ∧ kernel m d 0 ≤ 0.054037 := by
  have hm : 48 ≤ m := by have := h.box; omega
  have hl := diag_lower h.pos hm
  have hu := diag_upper h.pos (le_refl m)
  have h1 : 0.108025 ≤ diagValue 48/(4*√6) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [root_six.2,diag_bounds.1]
  have h2 : diagValue (2*m)/(4*√6) ≤ 0.108073 := by
    rw [div_le_iff₀ (by positivity)]
    have hx : 0 ≤ 1 / (((2*m:ℕ):ℝ)-1)^2 := by positivity
    linarith only [root_six.1,diag_bounds.2,diag_tail (show 48 ≤ 2*m by omega),hx]
  rw [show π/(4*√6)*diagValue 48 = π*(diagValue 48/(4*√6)) by ring] at hl
  rw [show π/(4*√6)*diagValue (2*m) = π*(diagValue (2*m)/(4*√6)) by ring,mul_div_assoc 2 (μ m)] at hu
  constructor
  · apply (mul_le_mul_iff_right₀ pi_pos).mp
    linarith only [hl,h.small,pi_gt_three,mul_le_mul_of_nonneg_left h1 pi_pos.le]
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  linarith only [hu,h.tail,h.small,pi_gt_three,mul_le_mul_of_nonneg_left h2 pi_pos.le]

def off (m : ℕ) (d : ℝ) := Cubic.total (kernel m d) - kernel m d 0

theorem Size.off (h : Size m d) :
    0.059768 ≤ CWalk.off m d ∧ CWalk.off m d ≤ 0.059828 := by
  unfold CWalk.off
  constructor <;> linarith only [h.mass.1,h.mass.2,h.diagonal.1,h.diagonal.2]

end CWalk

end Kondo
