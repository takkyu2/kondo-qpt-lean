module

public import Kondo.CWalkTail
public import Kondo.CWalkTotal
public import Kondo.CWalkValue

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

structure Size (m : ℕ) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1/10^15
  box : 10^64 ≤ m
  large : 10^20 ≤ (m:ℝ)*d

theorem large (hd : 0 < d) (hu : d ≤ 1/10^15) : ∀ᶠ m : ℕ in atTop, Size m d := by
  obtain ⟨M,hM⟩ := exists_nat_gt (10^20/d)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (10^64)] with m hm hl
  exact ⟨hd,hu,hl,(div_le_iff₀ hd).mp (hM.le.trans (by exact_mod_cast hm))⟩

theorem root_six : (2.44948:ℝ) ≤ √6 ∧ √6 ≤ 2.44949 := by
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 6),sqrt_nonneg (6:ℝ)]

theorem Size.tail (h : Size m d) : μ m/d ≤ 1/10^20 := by
  have hm := h.box
  apply (div_le_div_of_nonneg_right (μ_cap (by omega : 1 ≤ m)) h.pos.le).trans
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) h.large

theorem Size.mass (h : Size m d) :
    0.113805 ≤ Cubic.total (kernel m d) ∧ Cubic.total (kernel m d) ≤ 0.11384 := by
  have hm : 320 ≤ m := by have := h.box; omega
  have hl := lower h.pos hm
  have hu := upper h.pos (le_refl m)
  have h1 : 0.227611 ≤ value 320/(2*√6) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [root_six.2,value_bounds.1]
  have h2 : value m/(2*√6) ≤ 0.227679 := by
    rw [div_le_iff₀ (by positivity)]
    have hx : 0 ≤ 0.1 / ((m:ℝ)-1) :=
      div_nonneg (by norm_num) (by linarith [show (320:ℝ) ≤ m by exact_mod_cast hm])
    linarith only [root_six.1,value_bounds.2,value_tail hm,hx]
  rw [show π/(2*√6)*value 320 = π*(value 320/(2*√6)) by ring] at hl
  rw [show π/(2*√6)*value m = π*(value m/(2*√6)) by ring] at hu
  constructor
  · apply (mul_le_mul_iff_right₀ pi_pos).mp
    linarith only [hl,h.small,pi_gt_three,mul_le_mul_of_nonneg_left h1 pi_pos.le]
  apply (mul_le_mul_iff_right₀ pi_pos).mp
  linarith only [hu,h.tail,h.small,pi_gt_three,mul_le_mul_of_nonneg_left h2 pi_pos.le]

end CWalk

end Kondo
