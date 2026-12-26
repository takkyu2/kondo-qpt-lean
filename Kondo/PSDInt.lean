module

public import Kondo.BubblePSD

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V W : Type} [Fintype V] [Fintype W] {J : V → V → ℝ}
  {l r : W → V} {η : W → ℝ} {s d : ℝ}

theorem integral {A : ℝ → Matrix W W ℝ} {S : Set ℝ} (hs : MeasurableSet S)
    (h : ∀ t ∈ S, (A t).PosSemidef)
    (hi : ∀ i j, IntegrableOn (fun t => A t i j) S) :
    (Matrix.of fun i j => ∫ t in S, A t i j).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    simp only [conjTranspose_apply,star_trivial,of_apply]
    apply setIntegral_congr_fun hs
    intro t ht
    simpa using congrArg (fun M : Matrix W W ℝ => M i j) (h t ht).isHermitian.eq
  intro x
  have hu (i j : W) (_ : j ∈ univ) :
      IntegrableOn (fun t => star x i * (A t i j * x j)) S :=
    ((hi i j).mul_const _).const_mul _
  have hv (i : W) (_ : i ∈ univ) :
      IntegrableOn (fun t => ∑ j, star x i * (A t i j * x j)) S :=
    integrable_finsetSum _ (hu i)
  have hp : 0 ≤ ∫ t in S, ∑ i, ∑ j, star x i * (A t i j * x j) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hs] with t ht
    simpa only [Pi.zero_apply,mulVec,dotProduct,Finset.mul_sum] using (h t ht).dotProduct_mulVec_nonneg x
  rw [integral_finsetSum _ hv] at hp
  simp_rw [integral_finsetSum _ (hu _), integral_const_mul,integral_mul_const] at hp
  simpa only [mulVec,dotProduct,Finset.mul_sum,of_apply] using hp

theorem bubble (h : Function.Bijective (Sum.elim l r))
    (hj : ∀ i j, J i j = J j i)
    (he : ∀ i j, J (l i) (l j)*η j = -η i * J (r i) (r j))
    (hm : ∀ i j, i ≠ j → J (l i) (r j) = 0)
    (hc : ∀ i, 0 ≤ η i * J (l i) (r i)) (hsign : ∀ i, η i * η i = 1)
    (hs : 0 < s) :
    (Matrix.of fun i j => ‖freeR J s (l i) (r j)‖^2).PosSemidef := by
  convert (schur_square (cross_resolvent h hj he hm hc hs)).transpose using 1
  ext i j
  have hn : ‖(η j : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs,sq_abs,pow_two,hsign]
  have ht : freeR J s (r j) (l i) = freeR J s (l i) (r j) :=
    congrArg (fun M : Matrix V V ℂ => M (l i) (r j)) (free_trans hj s)
  simp only [transpose_apply,of_apply,colorD,diagonal_mul,submatrix_apply,ht,
    norm_mul,mul_pow,hn,one_mul]

end Mirror

end Kondo
