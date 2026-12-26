module

public import Kondo.CWalkPole

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

open MeasureTheory Set Levels

variable {f h : ℝ → ℝ} {C B : ℝ}

theorem int_lower (hd : 0 < d) (hi : IntegrableOn f (Ioi d))
    (hn : ∀ s, d < s → 0 ≤ f s) (hh : IntegrableOn h (Ioi 0))
    (hc : ∀ s ∈ Ioc 0 d, h s ≤ C) (hf : ∀ s, d < s → h s ≤ f s + B/s^2) :
    (∫ s in Ioi 0, h s) - d*C - B/d ≤ π * tails d f := by
  have h1 := Reverse.slice hd.le hh hc
  have hk := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hd).const_mul B
  have h2 : (∫ s in Ioi d, h s) ≤ (∫ s in Ioi d, f s + B*s^(-2:ℝ)) := by
    refine setIntegral_mono_on (hh.mono_set (Ioi_subset_Ioi hd.le)) (hi.add hk)
      measurableSet_Ioi fun s hs => ?_
    rw [Real.rpow_neg (hd.trans hs).le,Real.rpow_two,← div_eq_mul_inv]
    exact hf s hs
  rw [integral_add hi hk,integral_const_mul,integral_Ioi_rpow_of_lt
    (by norm_num : (-2:ℝ) < -1) hd] at h2
  norm_num [Real.rpow_neg hd.le,← div_eq_mul_inv] at h2
  have hp : ∀ᵐ s ∂volume.restrict (Ioi d), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hn s hs
  have h3 : (∫ s in Ioi (2*d), f s) ≤ ∫ s in Ioi d, f s :=
    setIntegral_mono_set hi hp (Eventually.of_forall fun _ hs =>
      lt_trans (by linarith : d < 2*d) hs)
  rw [tails,Nat.cast_ofNat,mul_div_cancel₀ _ pi_pos.ne']
  linarith only [h1,h2,h3]

end Routes

end Kondo
