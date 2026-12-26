module

public import Kondo.CoilGate
public import Kondo.RevKernel

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}

open MeasureTheory Set Levels
variable {lo hi : ℝ} {b v : ℕ → ℝ} {g : ℕ → ℝ → ℝ}

variable {x y : Honey L} {B : ℝ} {f : ℝ → ℝ}

theorem floor_pole (hd : Size L d) (hi : IntegrableOn f (Ioi 0))
    (hc : ∀ s, f s ≤ 12) (he : ∀ s, 0 < s → f s ≤ pole x y s+B/s^2) :
    (∫ s in Ioi 0, f s) - d*12 - B/d ≤ π*(2*freeK (honeyJ L) d y x) := by
  have hv := hd.pos
  have hh := pole_int hv x y
  have hk := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hv).const_mul B
  have hm : (∫ s in Ioi d, f s) ≤ (∫ s in Ioi d, pole x y s + B*s^(-2:ℝ)) := by
    refine setIntegral_mono_on (hi.mono_set (Ioi_subset_Ioi hv.le)) (hh.add hk)
      measurableSet_Ioi fun s hs => ?_
    rw [Real.rpow_neg (hv.trans hs).le,Real.rpow_two,← div_eq_mul_inv]
    exact he s (hv.trans hs)
  rw [integral_add hh hk,integral_const_mul,integral_Ioi_rpow_of_lt
    (by norm_num : (-2:ℝ) < -1) hv] at hm
  norm_num [Real.rpow_neg hv.le,← div_eq_mul_inv] at hm
  have h1 := Reverse.slice hv.le hi (fun s _ => hc s)
  have h2 : (∫ s in Ioi (2*d), pole x y s) ≤ ∫ s in Ioi d, pole x y s :=
    setIntegral_mono_set hh (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall fun _ hs => lt_trans (by linarith : d < 2*d) hs)
  rw [← pole_eq,tails,Nat.cast_ofNat,mul_div_cancel₀ _ pi_pos.ne']
  linarith only [hm,h1,h2]

theorem Gate.window (hg : Gate g v) (hp : Packet b m v lo hi) (hd : Size L d)
    (hm : m = (L+3)/2)
    (he : ∀ s, 0 < s →
      series (stop b m) g 160 s ≤ pole x y s + 3*mom (L+3) m/s^2 ∧
      pole x y s ≤ series (stop b m) g (2*m) s + 3*mom (L+3) m/s^2) :
    lo-0.000002 ≤ freeK (honeyJ L) d y x ∧ freeK (honeyJ L) d y x ≤ hi+0.000002 := by
  have hl := floor_pole hd (series_int _ hg.int _) (hg.cap160 hp) (fun s hs => (he s hs).1)
  have hu := hd.pole_high (series_int _ hg.int _) (series_nn hp.nn hg.nn _)
    (fun s hs => (he s hs).2)
  rw [hg.price] at hl hu
  have ht := (hd.half hm).2.2
  rw [mul_div_assoc] at hl hu ht
  constructor
  · apply le_of_mul_le_mul_left _ pi_pos
    linarith only [hl,ht,mul_le_mul_of_nonneg_left hp.low pi_pos.le,hd.cap,pi_gt_three]
  · apply le_of_mul_le_mul_left _ pi_pos
    linarith only [hu,ht,mul_le_mul_of_nonneg_left hp.high pi_pos.le,pi_gt_three]

end Coil

end Kondo
