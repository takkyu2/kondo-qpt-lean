module

public import Kondo.AxisFrame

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


def tilt (s : ℝ) (c : ℂ) := -conj c/(top s ‖c‖:ℂ)
def lead (s r : ℝ) := 1-r^2/top s r

theorem tilt_abs (hs : 0 < s) (c : ℂ) : ‖tilt s c‖ = ratio s ‖c‖ := by
  rw [tilt,norm_div,norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (top_pos hs _),ratio]

theorem tilt_lt (hs : 0 < s) (c : ℂ) : ‖tilt s c‖ < 1 := by
  rw [tilt_abs hs]
  exact lt_of_le_of_lt (ratio_max hs (norm_nonneg c)).2
    ((div_lt_one (by positivity)).mpr (by linarith))

theorem lead_max (hs : 0 < s) (r : ℝ) :
    0 ≤ lead s r ∧ lead s r ≤ gap s r := by
  have ha := (div_le_one (top_pos hs r)).mpr (top_min hs r).2.1
  exact ⟨sub_nonneg.mpr ha,by unfold lead; linarith only [(top_min hs r).1,(top_eq hs r).1]⟩

theorem leading (s : ℝ) (c : ℂ) : 1+c*tilt s c = (lead s ‖c‖ : ℂ) := by
  rw [tilt,← mul_div_assoc,mul_neg,Complex.mul_conj,Complex.normSq_eq_norm_sq,lead]
  push_cast
  ring

theorem trailing (hs : 0 < s) (hc : ‖c‖ ≤ 2) :
    ‖c + conj (tilt s c)‖ ≤ 2*gap s ‖c‖ := by
  let H := top s ‖c‖
  have ha : 1 ≤ H := (top_min hs _).1
  have ht : 0 < H := top_pos hs _
  have he : c + conj (tilt s c) = c * ↑(1-1/H : ℝ) := by
    rw [tilt,map_div₀,map_neg,starRingEnd_self_apply,Complex.conj_ofReal]
    push_cast
    unfold H
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (sub_nonneg.mpr ((div_le_one ht).mpr ha))]
  have hb := (div_le_one ht).mpr (top_min hs ‖c‖).2.1
  have hh : 1-1/H ≤ H-1 := by
    field_simp
    nlinarith only [sq_nonneg (H-1)]
  apply mul_le_mul hc _ (sub_nonneg.mpr ((div_le_one ht).mpr ha)) (by norm_num)
  have hh' : H-‖c‖^2/H = gap s ‖c‖ := (top_eq hs ‖c‖).1
  linarith only [hh,hh',hb]

theorem tilt_sq (s : ℝ) (hw : ‖w‖=1) :
    w*tilt s (1+w)^2 = ↑(ratio s ‖1+w‖^2) := by
  have hh : w*conj (1+w)=1+w := by
    rw [map_add,map_one,mul_add,mul_one,Radial.unit _ hw,add_comm]
  rw [tilt,div_pow,neg_sq,← mul_div_assoc,sq (conj _),← mul_assoc,hh,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,ratio,div_pow,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow]

end Axis

end Kondo
