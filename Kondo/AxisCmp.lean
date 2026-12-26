module

public import Kondo.AxisPeak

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


def rung (N : ℕ) [NeZero N] (f : ℂ → ℕ → ℂ) (m : ℕ) (j k : ZMod N) :=
  conj (root (k*j))*f (1+root k) m

variable {f : ℂ → ℕ → ℂ} {M : ℝ → ℂ → ℝ} {k : ZMod N}

theorem step_max (hs : 0 < s) (ha : 0 ≤ M s (1+root k))
    (he : ‖f (1+root k) m - ↑(M s (1+root k))*tilt s (1+root k)^m‖ ≤ 6*tiny s)
    (j : ZMod N) :
    ‖rung N f m j k‖ ≤ M s (1+root k)*ratio s ‖1+root k‖^m+6*tiny s := by
  rw [rung,norm_mul,Complex.norm_conj,root_norm,one_mul]
  have hh := (norm_sub_norm_le _ _).trans he
  rw [norm_mul,norm_pow,tilt_abs hs,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at hh
  linarith only [hh]

theorem step_min (_hs : 0 < s)
    (he : ‖f (1+root k) m - ↑(M s (1+root k))*tilt s (1+root k)^m‖ ≤ 6*tiny s)
    (j : ZMod N) (hj : (m=0 ∧ j=0) ∨ (m=2 ∧ j= -1)) :
    M s (1+root k)*ratio s ‖1+root k‖^m ≤ (rung N f m j k).re + 6*tiny s := by
  have hh : conj (root (k*j))*tilt s (1+root k)^m = ↑(ratio s ‖1+root k‖^m) := by
    rcases hj with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp
    simpa using tilt_sq s (root_norm k)
  have ht := Complex.re_le_norm (conj (root (k*j))*
    (↑(M s (1+root k))*tilt s (1+root k)^m - f (1+root k) m))
  rw [norm_mul,Complex.norm_conj,root_norm,one_mul,norm_sub_rev,mul_sub,mul_left_comm,
    hh,← Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re] at ht
  unfold rung
  linarith only [ht,he]

end Axis

end Kondo
