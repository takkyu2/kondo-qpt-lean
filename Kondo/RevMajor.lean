module

public import Kondo.TailOrder
public import Kondo.ReturnHoney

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

theorem int_upper (hd : 0 < d) (hi : IntegrableOn f (Ioi d))
    (hh : IntegrableOn h (Ioi 0)) (hn : ∀ s, 0 ≤ h s)
    (he : ∀ s, d < s → f s ≤ h s + B/s^2) :
    (∫ s in Ioi d, f s) ≤ (∫ s in Ioi 0, h s) + B/d := by
  have hu := hh.mono_set (Ioi_subset_Ioi hd.le)
  have hk := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hd).const_mul B
  have hm : (∫ s in Ioi d, f s) ≤ (∫ s in Ioi d, h s + B*s^(-2:ℝ)) := by
    refine setIntegral_mono_on hi (hu.add hk) measurableSet_Ioi fun s hs => ?_
    rw [Real.rpow_neg (hd.trans hs).le,Real.rpow_two,← div_eq_mul_inv]
    exact he s hs
  rw [integral_add hu hk,integral_const_mul,integral_Ioi_rpow_of_lt
    (by norm_num : (-2:ℝ) < -1) hd] at hm
  norm_num [Real.rpow_neg hd.le,← div_eq_mul_inv] at hm
  exact hm.trans (add_le_add_left (setIntegral_mono_set hh (Eventually.of_forall hn)
    (Eventually.of_forall (Ioi_subset_Ioi hd.le))) _)

end Reverse

end Kondo
