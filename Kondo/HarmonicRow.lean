module

public import Kondo.PoleGram

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

omit [Fintype D] in
theorem shell_uniform (sh : Shell J f) (hs : 0 < s) (i j : V) (a b : D) :
    ‖freeR J s (f j b) j‖ = ‖freeR J s (f i a) i‖ := by
  obtain ⟨p,h1,h2⟩ := sh.transit i j a b
  have hh := congrArg (fun T : Matrix V V ℂ => T (f i a) i)
    (Mirror.cov_pole p.site sh.refl sh.refl p.sq p.hop hs)
  simp only [submatrix_apply,colorD,mul_diagonal,diagonal_mul,h1,h2] at hh
  have hc (k : V) : ‖(p.sign k:ℂ)‖ = 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hx : p.sign k = 1 ∨ p.sign k = -1 := sq_eq_one_iff.mp (by rw [pow_two,p.sq])
    rcases hx with hi|hi <;> simp [hi]
  rw [hh,norm_mul,norm_mul,hc,hc,one_mul,mul_one]

theorem shell_energy (sh : Shell J f) (hs : 0 < s) (x : V) (a : D) :
    square (freeR J s * hopping J) x ≤ Fintype.card D * ‖freeR J s (f x a) x‖ := by
  rw [quality sh.refl hs,Matrix.mul_apply]
  apply le_trans ((Complex.re_le_norm _).trans (norm_sum_le _ _))
  simp only [hopping,of_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [sh.row x (fun j => ‖freeR J s j x‖)]
  simp_rw [shell_uniform sh hs x x a]
  simp

theorem lower_spectral (hj : ∀ i j, J i j = J j i) (hs : 0 < s)
    (B : Matrix V V ℂ) (x : V) :
    (square B x)^2 ≤
      (s^2*square B x + square (hopping J * B) x) * square (freeR J s * B) x := by
  have hi : (freeA J (-s))ᴴ = freeA J s := by
    rw [freeA_adj hj,Complex.ofReal_neg,mul_neg,neg_neg]
    rfl
  have he := gram_cs (freeA J (-s)*B) (freeR J s * B) x
  rw [conjTranspose_mul,hi,Matrix.mul_assoc,← Matrix.mul_assoc (freeA J s),free_right hj hs,
    one_mul,gram_entry,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  unfold square at *
  rwa [← free_energy hj,neg_sq] at he

theorem nearest (sh : Shell J f) (hs : 0 < s) (hb : 0 < b)
    (x : V) (a : D) (hz : square (hopping J) x = Fintype.card D)
    (h4 : square (hopping J*hopping J) x ≤ b * Fintype.card D) :
    1/(s^2+b) ≤ ‖freeR J s (f x a) x‖ := by
  have ht := lower_spectral sh.refl hs (hopping J) x
  rw [hz] at ht
  have hh := ht.trans (mul_le_mul (add_le_add le_rfl h4) (shell_energy sh hs x a)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  let _ : Nonempty D := ⟨a⟩
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card D : ℝ)^2)
  linarith

end Conduct

end Kondo
