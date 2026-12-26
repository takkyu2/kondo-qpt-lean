module

public import Kondo.AxisPower
public import Kondo.AxisLine

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} {h s d r t : ℝ} {u a z c w : ℂ}


theorem Wide.bound (hw : Wide N s) (c : ℂ) :
    ‖tilt s c ^ N‖ ≤ tiny s := by
  rw [norm_pow,tilt_abs hw.pos]
  exact hw.small (ratio_max hw.pos (norm_nonneg c)).1 (ratio_max hw.pos (norm_nonneg c)).2
    (by omega)

theorem Wide.escape (hw : Wide N s) (c : ℂ) :
    0.5 ≤ ‖1-tilt s c ^ N‖ := by
  have hh := norm_sub_norm_le (1:ℂ) (tilt s c ^ N)
  rw [norm_one] at hh
  linarith only [hh,hw.bound c,tiny_cap hw.pos]

theorem Wide.alias_neg (hw : Wide N s) (c : ℂ) (hm : N ≤ 4*(N-m)) :
    ‖back (tilt s c) N m‖ ≤ 2*tiny s := by
  rw [back,norm_div,norm_pow,Complex.norm_conj,← map_pow,← map_one (starRingEnd ℂ),
    ← map_sub,Complex.norm_conj,div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hw.escape c))]
  have h0 := ratio_max hw.pos (norm_nonneg c)
  rw [tilt_abs hw.pos]
  have hh := mul_le_mul_of_nonneg_left (hw.escape c) (tiny_pos hw.pos).le
  linarith only [hh,show ratio s ‖c‖^(N-m) ≤ tiny s from hw.small h0.1 h0.2 hm]

theorem Wide.alias_pos (hw : Wide N s) (c : ℂ) (m : ℕ) :
    ‖out (tilt s c) N m - tilt s c ^ m‖ ≤ 2*tiny s := by
  have he : 1-tilt s c ^ N ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (hw.escape c))
  have ht : out (tilt s c) N m - tilt s c ^ m =
      (tilt s c ^ m * tilt s c ^ N)/(1-tilt s c ^ N) := by
    unfold out
    field_simp
    ring
  rw [ht,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr he)]
  have hu := mul_le_of_le_one_left (norm_nonneg (tilt s c ^ N))
    (show ‖tilt s c ^ m‖ ≤ 1 by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (tilt_lt hw.pos c).le)
  linarith only [hu,hw.bound c,mul_le_mul_of_nonneg_left (hw.escape c) (tiny_pos hw.pos).le]

end Axis

end Kondo
