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
theorem quad0 (hl : -3/10 ≤ p) (hu : p ≤ -7/100) :
    0 ≤ 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hu
  rw [show 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 =
      54208414/32181715*(-7/100-p)^5 +
      1638138237403/80454287500*(p-(-3/10))*(-7/100-p)^4 +
      5862802263821709/135967745875000*(p-(-3/10))^2*(-7/100-p)^3 +
      23245524146460729/679838729375000*(p-(-3/10))^3*(-7/100-p)^2 +
      39508260128766721/3399193646875000*(p-(-3/10))^4*(-7/100-p) +
      99647363368307171/67983872937500000*(p-(-3/10))^5 by
    unfold main link share
    norm_num
    ring]
  positivity

set_option maxHeartbeats 700000 in
theorem quad1 (hl : -7/100 ≤ p) (hu : p ≤ 9/200) :
    0 ≤ 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hu
  rw [show 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 =
      99647363368307171/2124496029296875*(9/200-p)^5 +
      140909049589854629/849798411718750*(p-(-7/100))*(9/200-p)^4 +
      7243330747558821/33991936468750*(p-(-7/100))^2*(9/200-p)^3 +
      222543777027867909/1699596823437500*(p-(-7/100))^3*(9/200-p)^2 +
      24278084624810203/522952868750000*(p-(-7/100))^4*(9/200-p) +
      629398055384437333/67983872937500000*(p-(-7/100))^5 by
    unfold main link share
    norm_num
    ring]
  positivity

set_option maxHeartbeats 700000 in
theorem quad2 (hl : 9/200 ≤ p) (hu : p ≤ 4/25) :
    0 ≤ 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 := by
  have ha := sub_nonneg.mpr hl
  have hb := sub_nonneg.mpr hu
  rw [show 4*main p*link p*(1-p-0.0026*share (1-p))-share (1-p)^2 =
      629398055384437333/67983872937500000*(4/25-p)^5 +
      156891477630952347/3399193646875000*(p-(9/200))*(4/25-p)^4 +
      55177908041809991/424899205859375*(p-(9/200))^2*(4/25-p)^3 +
      84550408705736309/424899205859375*(p-(9/200))^3*(4/25-p)^2 +
      11877629189548676/84979841171875*(p-(9/200))^4*(4/25-p) +
      70825522741713952/2124496029296875*(p-(9/200))^5 by
    unfold main link share
    norm_num
    ring]
  positivity

end Gull

end Kondo
