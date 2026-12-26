module

public import Kondo.RevBound
public import Kondo.DiagMin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

open MeasureTheory Set Levels
variable {f h : ℝ → ℝ} {s d C B : ℝ}

variable {L : ℕ}
open Conduct

theorem onsite_eq (x : Honey L) (hs : 0 < s) :
    ‖freeR (honeyJ L) s x x‖^2 = s^2*qSq (honeyJ L) x s^2 := by
  have ha := congrArg Complex.re (bubble_sign honey_symm (honey_bip L) hs x x)
  rw [(honey_bip L).1] at ha
  simp only [Complex.mul_re,Complex.ofReal_one,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at ha
  have hb := Complex.normSq_eq_norm_sq (freeR (honeyJ L) s x x)
  rw [Complex.normSq_apply] at hb
  rw [← mul_pow,← on_site honey_symm hs]
  linarith only [ha,hb]

theorem adjacent (x : Honey L) (a t : Fin 3) (hs : 0 < s) :
    freeR (honeyJ L) s (honeyStep x t) x = freeR (honeyJ L) s (honeyStep x a) x := by
  obtain ⟨p,h1,h2⟩ := (honey_shell L).transit x x a t
  have hh := congrArg (fun T : Matrix (Honey L) (Honey L) ℂ => T (honeyStep x a) x)
    (Mirror.cov_pole p.site honey_symm honey_symm p.sq p.hop hs)
  simp only [submatrix_apply,colorD,mul_diagonal,diagonal_mul,h1,h2] at hh
  have hc := p.hop x (honeyStep x a)
  have ht (j : Fin 3) : honeyJ L x (honeyStep x j) = 1 :=
    bonds_at _ _ x (honey_inj x) j
  rw [h1,h2,ht,ht,one_mul] at hc
  have hv : (p.sign x : ℂ)*p.sign (honeyStep x a) = 1 := by
    rw [← Complex.ofReal_mul]
    exact_mod_cast hc.symm
  rw [hh]
  linear_combination freeR (honeyJ L) s (honeyStep x a) x * hv

end Reverse

end Kondo
