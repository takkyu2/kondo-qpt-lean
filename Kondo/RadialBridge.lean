module

public import Kondo.RadialAverage
public import Kondo.RadialCut

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open MeasureTheory Set Diffusion Levels
variable {L : ℕ} {h s d : ℝ}

theorem integral_below (hd : 0 < d) (r : Bool → ℂ) (k : Point L) :
    (∫ s in Ioi d, energy (kernel s) r k) ≤ π*(2*energy (freeK (honeyJ L) d) r k) := by
  have hi := energy_int r k hd
  have hm : ∀ᵐ s ∂volume.restrict (Ioi d), 0 ≤ energy (kernel s) r k :=
    Eventually.of_forall (fun s => Bloch.nonneg _ _ _)
  have hx : (∫ s in Ioi (2*d), energy (kernel s) r k) ≤ ∫ s in Ioi d, energy (kernel s) r k :=
    setIntegral_mono_set hi hm (Eventually.of_forall fun _ hs =>
      lt_trans (by linarith : d < 2*d) hs)
  rw [← energy_tails r k hd,tails,Nat.cast_ofNat,mul_div_cancel₀ _ pi_pos.ne']
  linarith

theorem bridge (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Point L}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (hh : 0 ≤ h) (hb : scatter 1 u v ≤ 2*h^2)
    (hd : 0 < d) (hd' : d ≤ 1/80000000) (hm : m < L+3)
    (hm' : m ≤ 400000000000) (r : Bool → ℂ) :
    0.996*pref h * (∑ n ∈ range m, coeff h n * twinPart (L+3) n (r true) (r false) u v) ≤
      π*(2*energy (freeK (honeyJ L) d) r k) := by
  let B (n : ℕ) := twinPart (L+3) n (r true) (r false) u v
  have hf (n : ℕ) : IntegrableOn (fun s => weight h n s * B n) (Ioi d) :=
    ((weight_int hh n).mono_set (Ioi_subset_Ioi hd.le)).mul_const _
  have hi : IntegrableOn (minor (L+3) m h (r true) (r false) u v) (Ioi d) :=
    integrable_finsetSum _ fun n _ => hf n
  have hs := setIntegral_mono_on hi (energy_int r k hd) measurableSet_Ioi
    (fun s hs => (lower_avg hu hv hk hk' (hd.trans hs) hh hb hm r).trans_eq
      (energy_kernel _ _ (hd.trans hs)).symm)
  refine le_trans ?_ (hs.trans (integral_below hd r k))
  unfold minor
  rw [Finset.mul_sum,integral_finsetSum _ (fun n _ => hf n)]
  refine sum_le_sum fun n hn => ?_
  rw [integral_mul_const,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (cut_weight hh hd hd' ((mem_range.mp hn).trans_le hm'))
    (twinPart_nn _ _ _ _ _ _)

end Radial

end Kondo
