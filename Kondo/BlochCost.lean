module

public import Kondo.BlochGram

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

theorem diag_co (x a b : ℂ) (s : ℝ) :
    (x*diag s a*conj (x*diag s b)).re =
      (‖x‖^2*s^2)/(den s a*den s b) := by
  rw [diag,diag,← mul_div_assoc,← mul_div_assoc,map_div₀,Complex.conj_ofReal,div_mul_div_comm,
    ← Complex.ofReal_mul,Complex.div_ofReal_re,Complex.mul_conj,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq,norm_mul,norm_mul,norm_neg,Complex.norm_I,
    Complex.norm_real,one_mul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem den_bar (s : ℝ) (z : ℂ) : den s (conj z) = den s z := by
  rw [den,den,Complex.norm_conj]

theorem column (x z : ℂ) (hs : 0 < s) :
    ‖x*diag s z‖^2+‖x*off s z‖^2 = ‖x‖^2/den s z := by
  rw [norm_mul,norm_mul,mul_pow,mul_pow,← mul_add,norm_off hs,← mul_div_assoc,mul_one]

def twin (x y a b : ℂ) := ‖x*a-y*b‖^2 + ‖y*conj a-x*conj b‖^2

def pieces (s : ℝ) (x y a b : ℂ) :=
  ‖x*diag s a-x*diag s b‖^2 + ‖y*diag s a-y*diag s b‖^2 +
    ‖x*off s a-y*off s b‖^2 + ‖y*off s (conj a)-x*off s (conj b)‖^2

theorem expand_cost (x y a b : ℂ) (hs : 0 < s) :
    pieces s x y a b = (‖x‖^2+‖y‖^2)/den s a + (‖x‖^2+‖y‖^2)/den s b -
    (2*((‖x‖^2+‖y‖^2)*s^2+(x*a*conj (y*b)).re+(y*conj a*conj (x*conj b)).re)) /
      (den s a*den s b) := by
  have h1 := column x a hs
  have h2 := column y (conj a) hs
  have h3 := column x (conj b) hs
  have h4 := column y b hs
  rw [show diag s (conj a) = diag s a by rw [diag,diag,den_bar],den_bar] at h2
  rw [show diag s (conj b) = diag s b by rw [diag,diag,den_bar],den_bar] at h3
  simp only [pieces,cross,diag_co,off_co,den_bar,div_eq_mul_inv] at *
  linarith only [h1,h2,h3,h4]

theorem price (x y a b : ℂ) (hs : 0 < s) :
    pieces s x y a b = twin x y a b/(den s a*den s b) := by
  rw [expand_cost _ _ _ _ hs,twin,cross,cross,norm_mul,norm_mul,norm_mul,norm_mul,
    Complex.norm_conj,Complex.norm_conj]
  have h1 := den_pos hs a
  have h2 := den_pos hs b
  field_simp
  unfold den
  ring

end Bloch

end Kondo
