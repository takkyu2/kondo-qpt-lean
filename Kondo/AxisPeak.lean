module

public import Kondo.AxisAlias

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Axis

open Real DOS Reverse Bloch Coil
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d r t : ℝ} {u a z c w : ℂ}


def massA (s : ℝ) (c : ℂ) := s/gap s ‖c‖
def massB (s : ℝ) (c : ℂ) := lead s ‖c‖/gap s ‖c‖

def waveA (N : ℕ) [NeZero N] (s : ℝ) (c : ℂ) (m : ℕ) :=
  (s:ℂ) * evenLine N c s m / N
def waveB (N : ℕ) [NeZero N] (s : ℝ) (c : ℂ) (m : ℕ) :=
  oddLine N c s (m+1) / N

theorem massA_bound (hs : 0 < s) (c : ℂ) : 0 ≤ massA s c ∧ massA s c ≤ 1 := by
  have ht := gap_pos hs ‖c‖
  exact ⟨div_nonneg hs.le ht.le,(div_le_one ht).mpr (by linarith only [hs,(gap_lower hs ‖c‖).1])⟩

theorem massB_bound (hs : 0 < s) (c : ℂ) : 0 ≤ massB s c ∧ massB s c ≤ 1 :=
  ⟨div_nonneg (lead_max hs _).1 (gap_pos hs _).le,(div_le_one (gap_pos hs _)).mpr
    (lead_max hs _).2⟩

omit [NeZero N] in
theorem peak_error (hw : Wide N s) (hm : N ≤ 4*(N-m)) (c : ℂ) (n : ℕ)
    (ha : 0 ≤ t) (hb : t ≤ 1) (hu : ‖u‖ ≤ 2)
    (he : a = ↑t * out (tilt s c) N n + u * back (tilt s c) N m) :
    ‖a - ↑t*tilt s c^n‖ ≤ 6*tiny s := by
  rw [he,add_sub_right_comm,← mul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have h1 := mul_le_mul hb (hw.alias_pos c n) (norm_nonneg _) zero_le_one
  have h2 := mul_le_mul hu (hw.alias_neg c hm) (norm_nonneg _) (by norm_num)
  linarith only [h1,h2]

theorem waveA_error (hw : Wide N s) (hm : N ≤ 4*(N-m)) (c : ℂ) :
    ‖waveA N s c m - ↑(massA s c)*tilt s c^m‖ ≤ 6*tiny s := by
  have hv := hw.box
  obtain ⟨ha,hb⟩ := massA_bound hw.pos c
  refine peak_error hw hm c m ha hb (u := ↑(massA s c)) ?_ ?_
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    linarith only [hb]
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hp := Complex.ofReal_ne_zero.mpr (gap_pos hw.pos ‖c‖).ne'
  rw [waveA,← mul_add,massA,Complex.ofReal_div]
  field_simp
  linear_combination (s:ℂ)*even_value hw.pos (by omega : m<N) c

theorem waveB_error (hw : Wide N s) (hm : N ≤ 4*(N-(m+1))) (hc : ‖c‖ ≤ 2) :
    ‖waveB N s c m - ↑(massB s c)*tilt s c^m‖ ≤ 6*tiny s := by
  have hv := hw.box
  obtain ⟨ha,hb⟩ := massB_bound hw.pos c
  refine peak_error hw hm c m ha hb (u := (c+conj (tilt s c))/↑(gap s ‖c‖)) ?_ ?_
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (gap_pos hw.pos _),
      div_le_iff₀ (gap_pos hw.pos _)]
    exact trailing hw.pos hc
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hp := Complex.ofReal_ne_zero.mpr (gap_pos hw.pos ‖c‖).ne'
  rw [waveB,massB,Complex.ofReal_div]
  field_simp
  linear_combination odd_value hw.pos (by omega : m+1<N) c

end Axis

end Kondo
