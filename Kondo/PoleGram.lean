module

public import Kondo.SignedCov
public import Kondo.Edge
public import Kondo.HoneyOrbit
public import Kondo.CubeOrbit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Set
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Conduct

variable {V D : Type} [Fintype V] [Fintype D] {J : V → V → ℝ} {s z d b : ℝ}
  {f : V → D → V} {A B : Matrix V V ℂ}

def square (A : Matrix V V ℂ) (x : V) := ∑ y, ‖A y x‖^2

theorem gram_cs (A B : Matrix V V ℂ) (x : V) :
    ‖(Aᴴ * B) x x‖^2 ≤ square A x * square B x := by
  rw [Matrix.mul_apply]
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _)
  simp only [norm_mul,conjTranspose_apply,norm_star]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem comm_pole (hj : ∀ i j, J i j = J j i) (hs : 0 < s) :
    freeR J s * hopping J = hopping J * freeR J s := by
  have hl := free_left hj hs
  have hr := free_right hj hs
  rw [show freeA J s = (Complex.I*s) • (1 : Matrix V V ℂ) + hopping J from rfl,
    mul_add,mul_smul_comm,mul_one] at hl
  rw [show freeA J s = (Complex.I*s) • (1 : Matrix V V ℂ) + hopping J from rfl,
    add_mul,smul_mul_assoc,one_mul] at hr
  exact add_left_cancel (hl.trans hr.symm)

theorem quality (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (x : V) :
    square (freeR J s * hopping J) x = ((hopping J * freeR J s) x x).re := by
  have hu : hopping J * freeA J s + (freeA J s)ᴴ * hopping J =
      (hopping J)ᴴ * hopping J + (hopping J)ᴴ * hopping J := by
    rw [freeA_adj hj,hopping_adj hj]
    change _ * ((_ : ℂ) • (1 : Matrix V V ℂ) + hopping J) + _ = _
    rw [mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,one_mul,neg_smul]
    abel
  have he := congrArg (fun A => (freeR J s)ᴴ * A * freeR J s) hu
  have hh : (hopping J * freeR J s)ᴴ + hopping J * freeR J s =
      (hopping J * freeR J s)ᴴ * (hopping J * freeR J s) +
      (hopping J * freeR J s)ᴴ * (hopping J * freeR J s) := by
    have hl : (freeR J s)ᴴ * (hopping J * freeA J s) * freeR J s = (hopping J * freeR J s)ᴴ := by
      rw [Matrix.mul_assoc,Matrix.mul_assoc,free_right hj hs,mul_one,conjTranspose_mul,hopping_adj hj]
    have hr : (freeR J s)ᴴ * ((freeA J s)ᴴ * hopping J) * freeR J s = hopping J * freeR J s := by
      rw [← Matrix.mul_assoc,← conjTranspose_mul,free_right hj hs,conjTranspose_one,one_mul]
    simp only [mul_add,add_mul,hl,hr] at he
    simpa only [conjTranspose_mul,Matrix.mul_assoc] using he
  rw [comm_pole hj hs]
  have ht := congrArg (fun A : Matrix V V ℂ => (A x x).re) hh
  simp only [Matrix.add_apply,Complex.add_re,gram_entry,Complex.ofReal_re,
    conjTranspose_apply,Complex.star_def,Complex.conj_re] at ht
  unfold square
  linarith

end Conduct

end Kondo
