module

public import Kondo.ReefShape

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


set_option maxHeartbeats 1200000 in
theorem margin_up {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ margin (9*r^2) (upper r) := by
  have hr := sub_nonneg.mpr h1
  rw [show margin (9*r^2) (upper r) =
      (2321*(1-r)^4 +
      9284*r*(1-r)^3 +
      13962*r^2*(1-r)^2 +
      6494*r^3*(1-r) +
      6795*r^4) by
    unfold margin aim upper
    ring]
  positivity

set_option maxHeartbeats 1200000 in
theorem slack_up {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ slack (9*r^2) (upper r) := by
  have hr := sub_nonneg.mpr h1
  rw [show slack (9*r^2) (upper r) =
      (5387041*(1-r)^8 +
      43096328*r*(1-r)^7 +
      142076116*r^2*(1-r)^6 +
      210490436*r^3*(1-r)^5 +
      136921073*r^4*(1-r)^4 +
      108623532*r^5*(1-r)^3 +
      16558810*r^6*(1-r)^2 +
      6795000*r^7*(1-r)) by
    unfold slack margin aim length2 leading trailing upper
    ring]
  positivity

set_option maxHeartbeats 1200000 in
theorem slack_down {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    0 ≤ slack (9*r^2) (lower (9*r^2)) := by
  have hr := sub_nonneg.mpr h1
  rw [show slack (9*r^2) (lower (9*r^2)) =
      (149681239*(1-r)^10 +
      1496812390*r*(1-r)^9 +
      6207828795*r^2*(1-r)^8 +
      13739133000*r^3*(1-r)^7 +
      17636406856*r^4*(1-r)^6 +
      14056371744*r^5*(1-r)^5 +
      8052346152*r^6*(1-r)^4 +
      3372069728*r^7*(1-r)^3 +
      482380960*r^8*(1-r)^2 +
      108720000*r^9*(1-r)) / 16 by
    unfold slack margin aim length2 leading trailing lower
    ring]
  positivity

end Reef

end Kondo
