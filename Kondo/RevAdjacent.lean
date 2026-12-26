module

public import Kondo.RevOnSite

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

open Conduct
variable {L : ℕ}

theorem hop_im {V : Type} [Fintype V] {J : V → V → ℝ}
    (hj : ∀ i j, J i j = J j i) (x : V) (hs : 0 < s) :
    ((hopping J * freeR J s) x x).im = -s*(freeR J s x x).re := by
  have hw := congrArg (fun B : Matrix V V ℂ => (B x x).im) (free_right hj hs)
  change ((((Complex.I*s) • (1:Matrix V V ℂ) + hopping J) * freeR J s) x x).im = _ at hw
  rw [add_mul,smul_mul_assoc,one_mul,Matrix.add_apply] at hw
  norm_num [Complex.mul_im,Complex.mul_re] at hw
  linarith

theorem adjacent_norm (x : Honey L) (a : Fin 3) (hs : 0 < s) :
    3*‖freeR (honeyJ L) s (honeyStep x a) x‖ = 1-s^2*qSq (honeyJ L) x s := by
  have he : (hopping (honeyJ L) * freeR (honeyJ L) s) x x =
      3 * freeR (honeyJ L) s (honeyStep x a) x := by
    change (hopping (honeyJ L) *ᵥ (freeR (honeyJ L) s).col x) x = _
    rw [honeyJ,DOS.bonds_action,Fin.sum_univ_three]
    simp only [Matrix.col_apply,Complex.ofReal_one,one_mul]
    simp_rw [show ∀ t, freeR (bonds honeyStep (fun _ _ => 1)) s (honeyStep x t) x =
      freeR (honeyJ L) s (honeyStep x a) x from fun t => adjacent x a t hs]
    ring
  have hv := free_full honey_symm hs x
  have hu := quality honey_symm hs x
  rw [comm_pole honey_symm hs,he] at hu
  have hw := hop_im honey_symm x hs
  rw [he] at hw
  have hr := congrArg Complex.re (bubble_sign honey_symm (honey_bip L) hs x x)
  rw [(honey_bip L).1] at hr
  simp only [Complex.mul_re,Complex.ofReal_one,Complex.neg_re,Complex.neg_im,
    Complex.one_re,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im] at hr
  have h0 : (freeR (honeyJ L) s x x).re = 0 := by
    have hh := Complex.normSq_eq_norm_sq (freeR (honeyJ L) s x x)
    rw [Complex.normSq_apply] at hh
    nlinarith only [hh,hr]
  norm_num [Complex.mul_im,Complex.mul_re,h0] at hw hu
  have hb := Complex.normSq_eq_norm_sq (freeR (honeyJ L) s (honeyStep x a) x)
  rw [Complex.normSq_apply] at hb
  have hn := free_col honey_symm hs x
  rw [← one_div,le_div_iff₀ (by positivity)] at hn
  unfold qSq
  unfold square at hu
  apply (sq_eq_sq₀ (by positivity) (by linarith)).mp
  have hi : (freeR (honeyJ L) s (honeyStep x a) x).im = 0 := by linarith only [hw]
  rw [hi] at hb
  rw [show 1 - s^2 * (∑ i, ‖freeR (honeyJ L) s i x‖ ^ 2) =
    3*(freeR (honeyJ L) s (honeyStep x a) x).re by linarith only [hu,hv]]
  linarith only [hb]

end Reverse

end Kondo
