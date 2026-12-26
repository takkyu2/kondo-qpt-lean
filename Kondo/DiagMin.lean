module

public import Kondo.EdgeBand
public import Kondo.TailOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set Real
open scoped Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

variable {a x : ℝ}

theorem on_site (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (x : V) :
    -(freeR J s x x).im = s * qSq J x s := by
  have h1 := quality hj hs x
  rw [comm_pole hj hs] at h1
  have h2 := free_full hj hs x
  have h3 := free_right hj hs
  unfold freeA at h3
  rw [add_mul,smul_mul_assoc,one_mul] at h3
  have he := congrArg (fun X : Matrix V V ℂ => (X x x).re) h3
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.mul_im,
    Complex.I_im,Complex.I_re,Complex.ofReal_re,Complex.ofReal_im,one_apply_eq,Complex.one_re] at he
  unfold square at h1
  unfold qSq
  unfold hopping at h1 h2
  apply le_antisymm <;> apply le_of_mul_le_mul_left _ hs <;> linarith

theorem spectral_min (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (x : V) (ha : 0 < a)
    (hz : (∑ j, (J x j)^2) ≤ a^2) : 1/(s^2+a^2) ≤ qSq J x s := by
  have hu : square (1 : Matrix V V ℂ) x = 1 := by
    rw [square,sum_eq_single x] <;> simp_all
  have he := lower_spectral hj hs (1 : Matrix V V ℂ) x
  rw [hu,mul_one,mul_one,mul_one,one_pow,second hj] at he
  rw [div_le_iff₀ (by positivity),mul_comm]
  exact he.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hz)
    (sum_nonneg fun _ _ => sq_nonneg _))

theorem local_min (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (x : V) (ha : 0 < a)
    (hz : (∑ j, (J x j)^2) ≤ a^2) : s/(s^2+a^2) ≤ ‖freeR J s x x‖ := by
  apply le_trans _ ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
  rw [on_site hj hs,div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (spectral_min hj hs x ha hz) hs.le

end Conduct

end Kondo
