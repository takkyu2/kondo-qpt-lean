module

public import Kondo.RadialGram
public import Kondo.RadialPhase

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


variable {w : ℝ}

theorem radius_eq (hu : ‖u‖=1) (hv : ‖v‖=1) (w : ℝ) :
    radius u v w = 3*w+(1-w)*scatter 1 u v/3 := by
  rw [radius,scatter_unit hu hv]
  ring

theorem norm_difference (a b : ℂ) (t : ℝ) :
    ‖a-(t:ℂ)*b‖^2 = (1-t)*‖a‖^2+t*‖a-b‖^2-t*(1-t)*‖b‖^2 := by
  rw [dminus,dminus,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [dotR,map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_im,Complex.ofReal_re]
  ring

theorem det_id (hu : ‖u‖=1) (hv : ‖v‖=1) (w : ℝ) :
    radius u v w^2 - ‖rootMean u v w‖^2 =
    w*(9-‖1+u^2+v^2‖^2) + (1-w)*((scatter 1 u v/3)^2 -
      ‖1+u^2+v^2-(1+u+v)^2/3‖^2) := by
  rw [radius,rootMean,mul_div_assoc ((1-w:ℝ):ℂ),norm_difference,scatter_unit hu hv,
    norm_div,norm_pow,show ‖(3:ℂ)‖=3 by norm_num]
  ring

theorem det_ge (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : w ≤ 1) :
    w*(9-‖1+u^2+v^2‖^2) ≤ radius u v w^2 - ‖rootMean u v w‖^2 := by
  rw [det_id hu hv]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr
    (pow_le_pow_left₀ (norm_nonneg _) (prod_sum u v) 2)))

theorem gap (hu : ‖u‖=1) (hv : ‖v‖=1) (hp : 0 < w) (hw : w ≤ 1)
    {E : ℝ} (he : 0 ≤ E)
    (hs : 2*(3*w+scatter 1 u v/3)*E ≤ w*(9-‖1+u^2+v^2‖^2)) :
    E ≤ radius u v w - ‖rootMean u v w‖ := by
  have hr := radius_eq hu hv w
  have hb := scatter_nn 1 u v
  have ht := hs.trans (det_ge hu hv hw)
  have hrp : 0 < radius u v w := by
    rw [hr]
    exact add_pos_of_pos_of_nonneg (by positivity)
      (div_nonneg (mul_nonneg (sub_nonneg.mpr hw) hb) (by norm_num))
  have hlg : 0 ≤ w*(9-‖1+u^2+v^2‖^2) := le_trans (by positivity) hs
  have hn : ‖rootMean u v w‖ ≤ radius u v w := by
    nlinarith only [hlg,det_ge hu hv hw,hrp]
  have ha : radius u v w + ‖rootMean u v w‖ ≤ 2*(3*w+scatter 1 u v/3) := by
    nlinarith only [hn,hr,mul_nonneg hp.le hb]
  apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg hrp (norm_nonneg (rootMean u v w)))
  nlinarith only [ht,mul_le_mul_of_nonneg_right ha he]

end Radial

end Kondo
