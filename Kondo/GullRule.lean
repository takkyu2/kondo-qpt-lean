module

public import Kondo.GullPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

theorem safe (hy : 0 ≤ y) :
    cost y ^ 2 * (y-0.003375*take y) ≤ take y ^ 2 := by
  rw [← charge_sq hy]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [(accounting hy).2]

theorem sharp (hy : 0.01 ≤ y) :
    cost y ^ 2 * (y-0.0026*take y) ≤ take y ^ 2 := by
  have hh : 0 ≤ y := by linarith
  have ht := (parts hh).1
  have hu := (parts hh).2.2
  have hv : take y^2 ≤ take y := by nlinarith
  have hj : 0.006625*(cost y)^2 ≤ take y := by
    linarith only [safe hh,hv,mul_le_mul_of_nonneg_left
      (show 0.006625 ≤ y-0.003375*take y by linarith) (sq_nonneg (cost y))]
  rw [← charge_sq hh]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hj,ht]

theorem dominates (hy : 0 ≤ y) (hw : 0 < w) (hs : take y ≤ w) (hc : 0 ≤ c)
    (hb : 0 ≤ b) (ht : cost y^2*(y-c*take y) ≤ take y^2)
    (hu : w^2+c*w*b ≤ y*b) : cost y^2 ≤ b := by
  have hp : 0 < y-c*w := by
    apply pos_of_mul_pos_left _ hb
    linarith only [hu,sq_pos_of_pos hw]
  apply le_of_mul_le_mul_right _ hp
  have hv := (parts hy).1
  linarith only [hu,ht,pow_le_pow_left₀ hv hs 2,
    mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg (cost y)) hc)]

end Gull

end Kondo
