module

public import Kondo.SpringDouble
public import Kondo.RadialPay

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Spring

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


theorem full_gap (hu : ‖u‖=1) (hv : ‖v‖=1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 0.4)
    (hx : 9-‖1+u^2+v^2‖^2=9*t^2) (hs : scatter 1 u v ≤ 2*(1.1*t)^2) :
    1.5*t^2 ≤ radius u v (0.2*t) - ‖rootMean u v (0.2*t)‖ := by
  have hw : 0.2*t ≤ 1 := by linarith
  have h0 := scatter_nn 1 u v
  have hd := scatter_dbl hu hv
  have h1 : scatter 1 u v ≤ 8*(0.2*t) := by
    nlinarith only [hs,ht,mul_le_mul_of_nonneg_left ht' ht.le]
  have h2 : (1-0.2*t)*scatter 1 u v ≤ 2.25*t^2 := by
    linarith only [hd,hx,mul_le_mul_of_nonneg_right h1 h0]
  have hr : 0 ≤ radius u v (0.2*t)-1.5*t^2 := by
    rw [radius_eq hu hv]
    linarith only [mul_le_mul_of_nonneg_left ht' ht.le,mul_nonneg (sub_nonneg.mpr hw) h0]
  rw [le_sub_comm]
  apply le_of_sq_le_sq _ hr
  have he := det_ge hu hv hw
  rw [hx] at he
  have hv' := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
  rw [radius_eq hu hv] at he ⊢
  linarith only [he,hv']

open Diffusion
variable {L : ℕ}

theorem full (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Point L}
    (hk : u^2=root k.1) (hk' : v^2=root k.2)
    {h t d M : ℝ} (hh : 0 ≤ h) (hb : scatter 1 u v ≤ 2*h^2)
    (hd : 0 < d) (hd' : d ≤ 1/80000000) (hm : m < L+3)
    (hm' : m ≤ 400000000000) (r : Bool → ℂ)
    (ht : 0 < t) (ht' : t ≤ 0.4) (hx : 9-‖1+u^2+v^2‖^2=9*t^2)
    (hs : scatter 1 u v ≤ 2*(1.1*t)^2)
    (hp : 0 ≤ M) (hf : M ≤ spreadFee (L+3) m h) (hg : M*(0.2*t) ≤ meanFee (L+3) m h) :
    0.996*pref h * (M*Bloch.mass r*(1.5*t^2)) ≤ π*energy (freeK (honeyJ L) d) r k := by
  have step (x y : ℂ) : M*len x y*(1.5*t^2) ≤
      ∑ n ∈ range m, coeff h n * Radial.part (L+3) n x y u v := by
    rw [sum_part]
    have hy : 0 ≤ var x y u v := sub_nonneg.mpr (mean_le _ _ _)
    have hh' : 0 ≤ len x y := by unfold len; positivity
    have hz := (mul_le_mul_of_nonneg_left (full_gap hu hv ht ht' hx hs) hh').trans
      (pair_fee hu hv x y (0.2*t))
    linarith only [mul_le_mul_of_nonneg_left hz hp,mul_le_mul_of_nonneg_right hf hy,
      mul_le_mul_of_nonneg_right hg (av_pos x y u v)]
  have ht := bridge hu hv hk hk' hh hb hd hd' hm hm' r
  have ha := step (r true) (r false)
  have hb' := step (conj (r false)) (conj (r true))
  simp only [len,Complex.norm_conj] at ha hb'
  simp only [twinPart,mul_add,sum_add_distrib] at ht
  unfold Bloch.mass
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add ha hb')
    (show 0 ≤ 0.996*pref h from mul_nonneg (by norm_num) (pref_pos hh).le)]

end Spring

end Kondo
