module

public import Kondo.SpringResult
public import Kondo.ReefResult

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

def Zone (y t : ℝ) :=
  0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ y ∧ (1.28-0.73*(1-t))*(1-t) ≤ y ∧
   (1/20000 ≤ √(1-t) → √(1-t) ≤ 0.4 → Spring.slope (√(1-t))*√(1-t) ≤ y)

theorem shell (hz : Zone y t) (hy : y ≤ 1/4) (hw : 0 ≤ w)
    (hl : y ≤ (1.28-0.73*w^2)*w^2) : √(1-t) ≤ w := by
  have hn := hz.1
  have hh := hz.2.2.2.1
  apply (sqrt_le_left hw).mpr
  by_contra! hu
  have hx : 1-t ≤ 1/2 := by
    by_contra! ht
    linarith only [hh,hy,mul_nonneg hn (sub_nonneg.mpr ht.le),ht,hn]
  linarith only [hh,hl,mul_pos (sub_pos.mpr hu)
    (show 0 < 1.28-0.73*((1-t)+w^2) by linarith)]

theorem inner (hz : Zone y t) (hy : y ≤ 0.155)
    (hw : 1/20000 ≤ w) (_hu : w ≤ 0.4) (hl : y ≤ Spring.slope w*w) :
    √(1-t) ≤ w := by
  have hx := shell hz (by linarith only [hy]) (by norm_num : (0:ℝ) ≤ 0.4)
    (by linarith only [hy])
  by_contra! hh
  have hs := hz.2.2.2.2 (hw.trans hh.le) hx
  unfold Spring.slope at hl hs
  have ha : 0 < 1+w := by linarith
  rw [div_mul_eq_mul_div,le_div_iff₀ ha] at hl
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hs
  linarith only [hl,hs,mul_pos (sub_pos.mpr hh)
    (show 0 < 0.69-0.29*(w+√(1-t))-y by linarith)]

end Gull

end Kondo
