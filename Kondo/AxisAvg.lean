module

public import Kondo.AxisImage
public import Kondo.AxisCmp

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


variable {f : ℂ → ℕ → ℂ} {M : ℝ → ℂ → ℝ}

theorem image_hi {j : ZMod N} {v : ZMod N → ℝ}
    (h : ∀ k, ‖rung N f m j k‖ ≤ v k + t) :
    ‖image N f m j‖ ≤ DOS.avg v + t := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh := (norm_sum_le univ _).trans (sum_le_sum fun k _ => h k)
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  rw [image,norm_div,Complex.norm_natCast,DOS.avg,ZMod.card]
  unfold rung at hh
  exact (div_le_div_of_nonneg_right hh hn.le).trans_eq (by field_simp)

theorem image_lo {j : ZMod N} {v : ZMod N → ℝ}
    (h : ∀ k, v k ≤ (rung N f m j k).re + t) :
    DOS.avg v ≤ ‖image N f m j‖ + t := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hh := sum_le_sum (s := univ) fun k _ => h k
  rw [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,← Complex.re_sum] at hh
  rw [image,norm_div,Complex.norm_natCast,DOS.avg,ZMod.card]
  unfold rung at hh
  exact (div_le_div_of_nonneg_right (hh.trans (add_le_add_left (Complex.re_le_norm _) _))
    hn.le).trans_eq (by field_simp)

def cost (M : ℝ → ℂ → ℝ) (s : ℝ) (m : ℕ) (k : ZMod N) :=
  M s (1+root k)*ratio s ‖1+root k‖^m

theorem cmp (hw : Wide N s)
    (ha : ∀ c, 0 ≤ M s c) (he : ∀ k : ZMod N,
      ‖f (1+root k) m - ↑(M s (1+root k))*tilt s (1+root k)^m‖ ≤ 6*tiny s)
    (j : ZMod N) :
    ‖image N f m j‖ ≤ DOS.avg (cost (N := N) M s m)+6*tiny s ∧
    ((m=0 ∧ j=0) ∨ (m=2 ∧ j= -1) →
      DOS.avg (cost (N := N) M s m) ≤ ‖image N f m j‖+6*tiny s) :=
  ⟨image_hi fun k => step_max hw.pos (ha (1+root k)) (he k) j,
   fun hj => image_lo fun k => step_min hw.pos (he k) j hj⟩

end Axis

end Kondo
