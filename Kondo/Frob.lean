module

public import Kondo.Seam
public import Kondo.Spread

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

def frob (A : Matrix V V ℂ) := ∑ i, ∑ j, ‖A i j‖^2
def diffSq (J K : V → V → ℝ) := ∑ i, ∑ j, (J i j-K i j)^2

theorem frob_trans (A : Matrix V V ℂ) : frob Aᵀ = frob A := by
  simp only [frob,transpose_apply]
  rw [sum_comm]

theorem frob_left (h : ∀ i j, J i j = J j i) (A : Matrix V V ℂ) (s : ℝ) :
    s^2 * frob A ≤ frob (freeA J s * A) := by
  unfold frob
  rw [sum_comm,sum_comm (f := fun i j => ‖(freeA J s*A) i j‖^2), Finset.mul_sum]
  exact sum_le_sum fun j _ => (le_add_of_nonneg_right (sum_nonneg fun i _ =>
    sq_nonneg ‖(hopping J * A) i j‖)).trans_eq (free_energy h s A j)

theorem frob_right (h : ∀ i j, J i j = J j i) (A : Matrix V V ℂ) (s : ℝ) :
    s^2 * frob A ≤ frob (A * freeA J s) := by
  have he : (freeA J s)ᵀ = freeA J s := by
    ext i j
    simp [freeA,h j i,Matrix.one_apply,eq_comm]
  rw [← frob_trans (A * _),transpose_mul,he,← frob_trans A]
  exact frob_left h Aᵀ s

theorem sandwich (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i)
    (hs : 0 < s) (h : freeA J s * A * freeA K s = B) :
    frob A ≤ frob B * (s^4)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm,
    show s^4 = s^2*s^2 by ring,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (frob_left hj A s) (sq_nonneg _)).trans
    ((frob_right hk _ _).trans_eq (congrArg frob h))

theorem matrix_change (hj : ∀ i j, J i j = J j i) (hk : ∀ i j, K i j = K j i)
    (hs : 0 < s) :
    frob (freeR J s - freeR K s) ≤ diffSq J K * (s^4)⁻¹ := by
  have he : freeA J s * (freeR J s - freeR K s) * freeA K s = hopping K - hopping J := by
    rw [mul_sub,free_right hj hs,sub_mul,one_mul,Matrix.mul_assoc,free_left hk hs,mul_one]
    change (_ + hopping K) - (_ + hopping J) = _
    abel
  have hh : frob (hopping K - hopping J) = diffSq J K := by
    simp only [frob,diffSq,hopping,Matrix.sub_apply,of_apply,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← neg_sub,neg_sq]
  exact (sandwich hj hk hs he).trans_eq (by rw [hh])

end Mirror

end Kondo
