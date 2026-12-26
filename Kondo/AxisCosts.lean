module

public import Kondo.AxisAvg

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


theorem down (hs : 0 < s) (M : ℝ → ℂ → ℝ) (ha : ∀ c, 0 ≤ M s c) (hm : n ≤ m) :
    DOS.avg (cost (N := N) M s m) ≤ DOS.avg (cost (N := N) M s n) := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha _)
  rw [← tilt_abs hs]
  exact pow_le_pow_of_le_one (norm_nonneg _) (tilt_lt hs _).le hm

theorem interpolate (N : ℕ) [NeZero N] (hs : 0 < s) :
    DOS.avg (cost (N := N) massB s 1) ≤
      0.225*DOS.avg (cost (N := N) massB s 0) + 1.112*DOS.avg (cost (N := N) massB s 2) := by
  rw [DOS.avg,DOS.avg,DOS.avg,← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,
    Finset.mul_sum,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun k _ => ?_
  unfold cost
  rw [pow_zero,pow_one,mul_one]
  have hh (x : ℝ) : x ≤ 0.225+1.112*x^2 := by
    linarith only [sq_nonneg (x-0.45),sq_nonneg x]
  linarith only [mul_le_mul_of_nonneg_left (hh (ratio s ‖1+root k‖)) (massB_bound hs (1+root k)).1]

theorem cmpA (hw : Wide N s) (hm : N ≤ 4*(N-m)) (j : ZMod N) :
    ‖partA s (m:ZMod N) j‖ ≤ DOS.avg (cost (N := N) massA s m)+6*tiny s ∧
    (m=2 → j= -1 → DOS.avg (cost (N := N) massA s m) ≤ ‖partA s (m:ZMod N) j‖+6*tiny s) := by
  rw [imageA]
  have ht := cmp (f := waveA N s) (m := m) (M := massA) hw (fun c => (massA_bound hw.pos c).1)
    (fun _ => waveA_error hw hm _) j
  exact ⟨ht.1,fun h1 h2 => ht.2 (.inr ⟨h1,h2⟩)⟩

theorem cmpB (hw : Wide N s) (hm : N ≤ 4*(N-(m+1))) (j : ZMod N) :
    ‖partB s (↑(m+1:ℕ)) j‖ ≤ DOS.avg (cost (N := N) massB s m)+6*tiny s ∧
    ((m=0 ∧ j=0) ∨ (m=2 ∧ j= -1) →
      DOS.avg (cost (N := N) massB s m) ≤ ‖partB s (↑(m+1:ℕ)) j‖+6*tiny s) := by
  rw [imageB]
  exact cmp hw (fun c => (massB_bound hw.pos c).1) (fun k => waveB_error hw hm
    ((norm_add_le _ _).trans (by simp; norm_num))) j

end Axis

end Kondo
