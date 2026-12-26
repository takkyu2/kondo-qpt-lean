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

theorem slice (hs : s ≤ d) (hi : IntegrableOn f (Ioi s))
    (hc : ∀ x ∈ Ioc s d, f x ≤ C) :
    (∫ x in Ioi s, f x) ≤ (d-s)*C + ∫ x in Ioi d, f x := by
  have hv := hi.mono_set (Ioc_subset_Ioi_self (a := d))
  rw [← Ioc_union_Ioi_eq_Ioi hs,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hv (hi.mono_set (Ioi_subset_Ioi hs))]
  refine add_le_add_left ((setIntegral_mono_on hv (integrableOn_const
    measure_Ioc_lt_top.ne) measurableSet_Ioc hc).trans_eq ?_) _
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hs),smul_eq_mul]

theorem tails_lower (hd : 0 < d) (hi : IntegrableOn f (Ioi d))
    (hn : ∀ s, d < s → 0 ≤ f s) (hh : IntegrableOn h (Ioi 0))
    (hc : ∀ s ∈ Ioc 0 d, h s ≤ C) (hf : ∀ s, d < s → h s ≤ f s) :
    (∫ s in Ioi 0, h s) - d*C ≤ π * tails d f := by
  have h1 := slice hd.le hh hc
  have h2 := setIntegral_mono_on (hh.mono_set (Ioi_subset_Ioi hd.le)) hi
    measurableSet_Ioi (fun s hs => hf s hs)
  have hp : ∀ᵐ s ∂volume.restrict (Ioi d), 0 ≤ f s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact hn s hs
  have h3 : (∫ s in Ioi (2*d), f s) ≤ ∫ s in Ioi d, f s :=
    setIntegral_mono_set hi hp (Eventually.of_forall fun _ hs =>
      lt_trans (by linarith : d < 2*d) hs)
  rw [tails,Nat.cast_ofNat,mul_div_cancel₀ _ pi_pos.ne']
  linarith only [h1,h2,h3]

theorem tails_upper (hd : 0 < d) (hi : IntegrableOn f (Ioi d))
    (hc : ∀ s ∈ Ioc d (2*d), f s ≤ C/d) :
    π * tails d f ≤ (∫ s in Ioi d, f s) + C := by
  have hh := slice (by linarith : d ≤ 2*d) hi hc
  rw [show 2*d-d = d by ring,mul_div_cancel₀ _ hd.ne'] at hh
  rw [tails,Nat.cast_ofNat,mul_div_cancel₀ _ pi_pos.ne']
  linarith only [hh]

end Reverse

end Kondo
