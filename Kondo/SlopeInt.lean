module

public import Kondo.Frob

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

namespace Mirror

variable {V : Type} [Fintype V] {J K L : V → V → ℝ} {s d t : ℝ}
  {η f : V → ℝ} {A B : Matrix V V ℂ}

theorem pole_slope (hj : ∀ i j, J i j = J j i) (hs : 0 < s) (f : V → ℝ) :
    (∑ i, ∑ j, (f i-f j)^2 * ‖freeR J s i j‖^2) ≤ edges J f * (s^4)⁻¹ := by
  have he : freeA J s * (colorD f * freeR J s - freeR J s * colorD f) * freeA J s =
      freeA J s * colorD f - colorD f * freeA J s := by
    rw [mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,free_right hj hs,one_mul,
      sub_mul,Matrix.mul_assoc _ (freeR J s) _,free_left hj hs,mul_one]
  have hu := sandwich hj hj hs he
  have hh : frob (freeA J s * colorD f - colorD f * freeA J s) = edges J f := by
    unfold frob edges
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [coord_comm,← Complex.ofReal_sub,← Complex.ofReal_mul,Complex.norm_real,
        Real.norm_eq_abs,sq_abs,← neg_sub (f i),mul_neg,neg_sq]
  rw [hh] at hu
  simp only [frob,colorD,Matrix.sub_apply,diagonal_mul,mul_diagonal] at hu
  refine le_trans (le_of_eq ?_) hu
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [mul_comm (freeR J s i j),← sub_mul,← Complex.ofReal_sub,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem integral_bound {p : ℝ} {u : V → V → ℝ → ℝ} (hd : 0 < d)
    (hi : ∀ i j, IntegrableOn (u i j) (Set.Ioi d))
    (hp : ∀ s > d, (∑ i, ∑ j, u i j s) ≤ p * (s^4)⁻¹) :
    (∑ i, ∑ j, ∫ s in Set.Ioi d, u i j s) ≤ p / (3*d^3) := by
  have ho (i : V) (_ : i ∈ univ) := integrable_finsetSum univ (fun j _ => hi i j)
  have ht := (integrableOn_Ioi_rpow_of_lt (a := -4) (by norm_num) hd).const_mul p
  simp_rw [← integral_finsetSum univ (fun j _ => hi _ j)]
  rw [← integral_finsetSum univ ho]
  apply (setIntegral_mono_on (integrable_finsetSum univ ho) ht
    measurableSet_Ioi (fun s hs => ?_)).trans
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) hd]
    norm_num [Real.rpow_neg hd.le]
    exact le_of_eq (by field_simp)
  have h0 := hd.trans (show d < s from hs)
  rw [Real.rpow_neg h0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact hp s hs

end Mirror

end Kondo
