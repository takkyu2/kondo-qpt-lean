module

public import Kondo.RadialDet
public import Kondo.RadialValues
public import Kondo.RadialBridge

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


open Diffusion
variable {L : ℕ} {h w d M E : ℝ}

theorem part_pay (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : 0 < w) (hw' : w ≤ 1)
    (he : 0 ≤ E) (hs : 2*(3*w+scatter 1 u v/3)*E ≤ w*(9-‖1+u^2+v^2‖^2))
    (hp : 0 ≤ M) (hf : M ≤ spreadFee N m h) (hg : M*w ≤ meanFee N m h) (x y : ℂ) :
    M*len x y*E ≤ ∑ n ∈ range m, coeff h n * part N n x y u v := by
  rw [sum_part]
  have hy : 0 ≤ var x y u v := sub_nonneg.mpr (mean_le _ _ _)
  have hx : 0 ≤ len x y := by unfold len; positivity
  have ht := (mul_le_mul_of_nonneg_left (gap hu hv hw hw' he hs) hx).trans (pair_fee hu hv x y w)
  linarith only [mul_le_mul_of_nonneg_left ht hp,mul_le_mul_of_nonneg_right hf hy,
    mul_le_mul_of_nonneg_right hg (av_pos x y u v)]

theorem pay (hu : ‖u‖=1) (hv : ‖v‖=1) {k : Point L}
    (hk : u^2=root k.1) (hk' : v^2=root k.2) (hh : 0 ≤ h) (hb : scatter 1 u v ≤ 2*h^2)
    (hd : 0 < d) (hd' : d ≤ 1/80000000) (hm : m < L+3)
    (hm' : m ≤ 400000000000) (r : Bool → ℂ)
    (hw : 0 < w) (hw' : w ≤ 1) (he : 0 ≤ E)
    (hs : 2*(3*w+scatter 1 u v/3)*E ≤ w*(9-‖1+u^2+v^2‖^2))
    (hp : 0 ≤ M) (hf : M ≤ spreadFee (L+3) m h) (hg : M*w ≤ meanFee (L+3) m h) :
    0.996*pref h * (M*Bloch.mass r*E) ≤ π*energy (freeK (honeyJ L) d) r k := by
  have ht := bridge hu hv hk hk' hh hb hd hd' hm hm' r
  have ha := part_pay hu hv hw hw' he hs hp hf hg (r true) (r false)
  have hb' := part_pay hu hv hw hw' he hs hp hf hg (conj (r false)) (conj (r true))
  simp only [len,Complex.norm_conj] at ha hb'
  simp only [twinPart,mul_add,sum_add_distrib] at ht
  unfold Bloch.mass
  linarith only [ht,mul_le_mul_of_nonneg_left (add_le_add ha hb')
    (show 0 ≤ 0.996*pref h from mul_nonneg (by norm_num) (pref_pos hh).le)]

end Radial

end Kondo
