module

public import Kondo.SpringSides
public import Kondo.RadialBound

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


theorem scatter_dbl (hu : ‖u‖=1) (hv : ‖v‖=1) :
    scatter 1 u v*(4-scatter 1 u v/2) ≤ 9-‖1+u^2+v^2‖^2 := by
  have hi := doubled norm_one hu
  have hj := doubled norm_one hv
  have hk := doubled hu hv
  rw [one_pow] at hi hj
  have hs := sides 1 u v
  rw [← scatter_unit (by rw [norm_pow,hu,one_pow]) (by rw [norm_pow,hv,one_pow])]
  unfold scatter at hs ⊢
  rw [hi,hj,hk]
  linarith only [hs]

theorem size_scatter {S k z : ℝ} (_hS : 0 ≤ S) (hz : 0 ≤ z) (hz' : z ≤ 0.5)
    (hk : 1 ≤ k) (hk' : k ≤ 1.2) (hv : 9 ≤ 2*k^2*(4-(k*z)^2))
    (ha : S ≤ 13.5*z^2) (hb : S*(4-S/2) ≤ 9*z^2) :
    S ≤ 2*(k*z)^2 := by
  have hs : S ≤ 3.375 := by nlinarith
  have ht : 2*(k*z)^2 ≤ 0.72 := by
    have hh : 0 ≤ k*z := mul_nonneg (by linarith) hz
    nlinarith only [pow_le_pow_left₀ hh (mul_le_mul hk' hz' hz (by norm_num)) 2]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 4-S/2-(k*z)^2)
  linarith only [hb,mul_le_mul_of_nonneg_right hv (sq_nonneg z)]

end Spring

end Kondo
