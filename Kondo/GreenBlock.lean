module

public import Kondo.Cut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

theorem split (h : Function.Bijective (Sum.elim l r)) (A B : Matrix V V ℂ)
    (u : W → V) :
    A.submatrix u l * B.submatrix l l + A.submatrix u r * B.submatrix r l =
      (A * B).submatrix u l := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, submatrix_apply]
  rw [← Equiv.sum_comp (Equiv.ofBijective _ h)
    (fun k => A (u i) k * B k (l j)), Fintype.sum_sum_type]
  rfl

omit [Fintype V] [Fintype W] in
theorem sub_one (h : Function.Bijective (Sum.elim l r)) :
    (1 : Matrix V V ℂ).submatrix l l = 1 ∧
    (1 : Matrix V V ℂ).submatrix r l = 0 ∧ (1 : Matrix V V ℂ).submatrix l r = 0 := by
  have hi (i j : W) : l i = l j ↔ i = j := by
    simpa using (@Function.Injective.eq_iff _ _ _ h.1 (.inl i) (.inl j))
  have hd (i j : W) : r i ≠ l j := by
    intro he
    have := @h.1 (.inr i) (.inl j) he
    contradiction
  refine ⟨?_,?_,?_⟩ <;> ext i j <;>
    simp [Matrix.one_apply,hi,hd,Ne.symm (hd j i)]

theorem green {A X Y D S : Matrix W W ℂ}
    (hS : Sᴴ = S) (hD : Dᴴ = D) (hp : (S*D).PosSemidef)
    (hX : A * X + D * Y = 1) (hY : Aᴴ * (S*Y) = S*D*X) :
    (S*Y).PosSemidef := by
  have he : S*Y = Xᴴ * (S*D) * X + Yᴴ * (S*D) * Y := by
    calc
      S*Y = (A * X + D * Y)ᴴ * (S*Y) := by rw [hX,conjTranspose_one,one_mul]
      _ = _ := by
        rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,hD,add_mul,
          Matrix.mul_assoc,hY]
        have hc := hp.isHermitian.eq
        rw [conjTranspose_mul,hS,hD] at hc
        simp only [Matrix.mul_assoc,← Matrix.mul_assoc D S,hc]
  rw [he]
  exact (hp.conjTranspose_mul_mul_same X).add (hp.conjTranspose_mul_mul_same Y)

end Mirror

end Kondo
