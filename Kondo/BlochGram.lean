module

public import Kondo.WalkShift

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Bloch

open Real DOS Diffusion
open scoped ComplexConjugate

variable {N L : ℕ} [NeZero N] {x y a b z u v : ℂ} {s d g r t : ℝ}

def den (s : ℝ) (z : ℂ) := s^2+‖z‖^2
def diag (s : ℝ) (z : ℂ) := -Complex.I*s/(den s z:ℂ)
def off (s : ℝ) (z : ℂ) := z/(den s z:ℂ)

theorem den_pos (hs : 0 < s) (z : ℂ) : 0 < den s z := by unfold den; positivity

theorem cross (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x*conj y).re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem norm_off (hs : 0 < s) (z : ℂ) :
    ‖diag s z‖^2+‖off s z‖^2 = 1/den s z := by
  simp only [diag,off,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,div_pow,sq_abs]
  unfold den
  field_simp

theorem off_co (x y a b : ℂ) (s : ℝ) :
    (x*off s a*conj (y*off s b)).re =
      (x*a*conj (y*b)).re/(den s a*den s b) := by
  rw [off,off,← mul_div_assoc,← mul_div_assoc,map_div₀,Complex.conj_ofReal,div_mul_div_comm,
    ← Complex.ofReal_mul,Complex.div_ofReal_re]

end Bloch

end Kondo
