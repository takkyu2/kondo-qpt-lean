module

public import Kondo.GullPrice
public import Kondo.GullPolys

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

set_option maxHeartbeats 700000 in
theorem order0 (hl : 4/25 ≤ p) (hu : p ≤ 3/4) :
    0 ≤ main p-link p := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hu
  rw [show main p-link p =
      159778/5134475*(3/4-p)^3 +
      2340923/1026895*(p-(4/25))*(3/4-p)^2 +
      1395346/205379*(p-(4/25))^2*(3/4-p) +
      2121775/410758*(p-(4/25))^3 by
    unfold main link
    norm_num
    ring]
  positivity

end Gull

end Kondo
