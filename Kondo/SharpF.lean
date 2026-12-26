module

public import Kondo.PoleTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

def atanDiff (y : ℝ) := 2 * Real.arctan y - Real.arctan (2*y)

theorem atanDiff_slope (y : ℝ) :
    HasDerivAt atanDiff (6*y^2/((1+y^2)*(1+4*y^2))) y := by
  have he := ((Real.hasDerivAt_arctan y).const_mul 2).sub
    (((hasDerivAt_id' y).const_mul 2).arctan)
  convert he using 1
  · rfl
  field_simp
  ring

theorem atanDiff_bounds {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ atanDiff y ∧ atanDiff y ≤ 2*y^3 := by
  have h0 : atanDiff 0 = 0 := by simp [atanDiff]
  constructor
  · rw [← h0]
    exact monotone_of_hasDerivAt_nonneg atanDiff_slope (fun x => by dsimp; positivity) hy
  have hm : Monotone (fun x => 2*x^3 - atanDiff x) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun x => (((hasDerivAt_id' x).pow 3).const_mul 2).sub (atanDiff_slope x))
    intro x
    norm_num
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x^2),sq_nonneg (x^3)]
  have ht := hm hy
  norm_num [h0] at ht
  linarith

theorem cutF_reflect {d : ℝ} (hd : 0 < d) (x : ℝ) :
    cutF d (-x) = 1 - cutF d x := by
  rw [cutF_eq hd,cutF_eq hd,neg_div,neg_div,Real.arctan_neg,Real.arctan_neg]
  ring

theorem cutF_pos {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    cutF d x = atanDiff (d/x) / Real.pi := by
  have h1 : x/d = (d/x)⁻¹ := (inv_div _ _).symm
  have h2 : x/(2*d) = (2*(d/x))⁻¹ := by rw [← mul_div_assoc,inv_div]
  rw [cutF_eq hd,h1,h2,Real.arctan_inv_of_pos (by positivity : 0 < d/x),
    Real.arctan_inv_of_pos (by positivity : 0 < 2*(d/x)),atanDiff]
  field_simp
  ring

theorem cutF_bounds {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    0 ≤ cutF d x ∧ cutF d x ≤ 2*d^2/(d^2+x^2) := by
  rw [cutF_pos hd hx]
  have hs := atanDiff_bounds (by positivity : 0 ≤ d/x)
  refine ⟨div_nonneg hs.1 Real.pi_pos.le,?_⟩
  rcases le_total x d with h|h
  · apply le_trans (b := 1)
    · rw [div_le_iff₀ Real.pi_pos,atanDiff]
      linarith [Real.arctan_lt_pi_div_two (d/x),
        Real.arctan_nonneg.mpr (by positivity : 0 ≤ 2*(d/x))]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hy : d/x ≤ 1 := (div_le_one hx).mpr h
  calc
    _ ≤ (d/x)^2 := by
      rw [div_le_iff₀ Real.pi_pos]
      nlinarith [Real.pi_gt_three,mul_le_mul_of_nonneg_left hy (sq_nonneg (d/x)),
        mul_le_mul_of_nonneg_left (show 2 ≤ Real.pi by linarith [Real.pi_gt_three]) (sq_nonneg (d/x))]
    _ ≤ 2*d^2/(d^2+x^2) := by
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le h 2) (sq_nonneg d)]

end Kondo
