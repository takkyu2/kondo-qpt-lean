module

public import Kondo.RadialLaws
public import Kondo.JointScale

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


variable {A D H P : ℝ}

theorem tail_small : Joint.rem 54000 ≤ 0.002545 := by
  have h1 : √(2:ℝ) ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have h2 : (232:ℝ) ≤ √(54000-1:ℝ) := by apply le_sqrt_of_sq_le; norm_num
  rw [Joint.rem]
  push_cast
  calc
    _ ≤ ((1.4143:ℝ)*((5/6)*(1/232))+(5/12)/54000)/2 := by gcongr
    _ ≤ _ := by norm_num

theorem numbers (ha : 0.22384 ≤ A) (hd : 0.13278 ≤ D) (hd' : D ≤ 0.1342)
    (hk : A-D ≤ 0.09106) (hh : H ≤ 0.00008) (hp : 0 ≤ P) :
    let a := (1:ℝ)/256
    let c := 1/12+0.000037/D
    let v := √((1/(6*a)+32*a)*((A-D)/4+D*c+0.02606*H))
    let ε := (1:ℝ)/10000000000
    0.0542-0.2892*P ≤ c-√c*P-(0.05328*H+ε)/(0.00225*D)-0.000135/4-
      (v*Joint.rem 54000+2*(0.02606*H+5.83*a^2)+a/32+ε)/A := by
  intro a c v ε
  have ha' : 0 < A := by linarith
  have hD : 0 < D := by linarith
  have h1 : 0.083609 ≤ c := by
    rw [show c=1/12+0.000037/D from rfl,← sub_le_iff_le_add',le_div_iff₀ hD]
    linarith
  have h2 : c ≤ 0.08362 := by
    rw [show c=1/12+0.000037/D from rfl,← le_sub_iff_add_le',div_le_iff₀ hD]
    linarith
  have h3 : √c ≤ 0.2892 := by rw [sqrt_le_left (by norm_num)]; linarith
  have h4 : v ≤ 1.207 := by
    unfold v a
    rw [sqrt_le_left (by norm_num)]
    linarith only [hk,hh,mul_le_mul hd' h2 (by linarith : 0 ≤ c) (by norm_num)]
  have h5 : (0.05328*H+ε)/(0.00225*D) ≤ 0.014268 := by
    rw [div_le_iff₀ (by positivity)]
    unfold ε
    linarith
  have h6 : (v*Joint.rem 54000+2*(0.02606*H+5.83*a^2)+a/32+ε)/A ≤ 0.015083 := by
    rw [div_le_iff₀ ha']
    unfold a ε
    linarith only [ha,hh,mul_le_mul h4 tail_small (Joint.rem_nonneg 54000) (by norm_num)]
  linarith only [h1,h5,h6,mul_le_mul_of_nonneg_right h3 hp]

end Radial

end Kondo
