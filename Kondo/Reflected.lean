module

public import Kondo.SignedBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

theorem cross_resolvent (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i)
    (he : ∀ i j, J (l i) (l j)*η j = -η i * J (r i) (r j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η i * J (l i) (r i)) (hs : 0 < s) :
    (colorD η * (freeR J s).submatrix r l).PosSemidef := by
  have hX := split h (freeA J s) (freeR J s) l
  have hY := split h (freeA J s) (freeR J s) r
  obtain ⟨h1,h2⟩ := across h hj hm s
  rw [free_right hj hs,(sub_one h).1,h1] at hX
  rw [free_right hj hs,(sub_one h).2.1,h2] at hY
  refine green (by simp [colorD]) (by simp [colorD]) ?_ hX ?_
  · rw [colorD,colorD,diagonal_mul_diagonal]
    apply PosSemidef.diagonal
    intro i
    change (0 : ℂ) ≤ (η i : ℂ) * (J (l i) (r i) : ℂ)
    simp [← Complex.ofReal_mul,hc]
  rw [← Matrix.mul_assoc,parallel h hj he,neg_mul,Matrix.mul_assoc,Matrix.mul_assoc,
    eq_neg_of_add_eq_zero_right hY,mul_neg,neg_neg]

end Mirror

end Kondo
