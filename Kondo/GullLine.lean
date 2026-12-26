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
theorem line0 (hl : 4/25 ≤ p) (hu : p ≤ 3/4) :
    0 ≤ (main p+link p)^2*(1-p-0.0026*share (1-p))-share (1-p)^2 := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hu
  rw [show (main p+link p)^2*(1-p-0.0026*share (1-p))-share (1-p)^2 =
      930570645616338946/32857976635500859375*(3/4-p)^7 +
      3301575953313656953/6571595327100171875*(p-(4/25))*(3/4-p)^6 +
      22918182964866146951/2628638130840068750*(p-(4/25))^2*(3/4-p)^5 +
      44669985523847247299/1051455252336027500*(p-(4/25))^3*(3/4-p)^4 +
      926298761029951301/10514552523360275*(p-(4/25))^4*(3/4-p)^3 +
      710124155385640509/8411642018688220*(p-(4/25))^5*(3/4-p)^2 +
      105533948299328865/3364656807475288*(p-(4/25))^6*(3/4-p) +
      2800265828883975/6729313614950576*(p-(4/25))^7 by
    unfold main link share
    norm_num
    ring]
  positivity

end Gull

end Kondo
