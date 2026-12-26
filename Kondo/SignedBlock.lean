module

public import Kondo.GreenBlock

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

omit [Fintype V] [Fintype W] in
theorem across (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i)
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0) (s : ℝ) :
    (freeA J s).submatrix l r = colorD (fun i => J (l i) (r i)) ∧
    (freeA J s).submatrix r l = colorD (fun i => J (l i) (r i)) := by
  have ha (u v : W → V) (hu : (1 : Matrix V V ℂ).submatrix u v = 0) :
      (freeA J s).submatrix u v = (hopping J).submatrix u v := by
    change (_ + hopping J).submatrix u v = _
    simp only [submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,hu,smul_zero,zero_add]
  rw [ha l r (sub_one h).2.2,ha r l (sub_one h).2.1]
  constructor <;> ext i j <;> by_cases he : i = j
  · simp [he,hopping,colorD]
  · simp [hopping,colorD,diagonal_apply_ne _ he,hm i j he]
  · simp [he,hopping,colorD,hj (r j)]
  · simp [hopping,colorD,diagonal_apply_ne _ he,hj (r i),hm j i (Ne.symm he)]

omit [Fintype V] in
theorem parallel (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i)
    (he : ∀ i j, J (l i) (l j)*η j = -η i * J (r i) (r j)) (s : ℝ) :
    ((freeA J s).submatrix l l)ᴴ * colorD η =
      -(colorD η * (freeA J s).submatrix r r) := by
  have hr : (1 : Matrix V V ℂ).submatrix r r = 1 := by
    have hi (i j : W) : r i = r j ↔ i = j := by
      simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inr i) (.inr j))
    ext i j
    simp [Matrix.one_apply,hi]
  have hu : ((hopping J).submatrix l l)ᴴ * colorD η =
      -(colorD η * (hopping J).submatrix r r) := by
    ext i j
    simp [colorD,hopping,hj (l j)]
    exact_mod_cast (by linarith only [he i j] : J (l i) (l j)*η j = -(η i * J (r i) (r j)))
  unfold freeA
  simp only [submatrix_add,submatrix_smul,Pi.add_apply,Pi.smul_apply,(sub_one h).1,hr,conjTranspose_add,
    conjTranspose_smul,conjTranspose_one,add_mul,mul_add,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one]
  unfold hopping at hu
  rw [hu]
  simp [add_comm]

end Mirror

end Kondo
