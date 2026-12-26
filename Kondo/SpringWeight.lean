module

public import Kondo.RadialPair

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


theorem weight {x y z a b c r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hs : a+b+c=t) (hd : 2*(a^2+b^2+c^2) ≤ t^2)
    (hm : 2*(x+y+z) = r^2-3)
    (hg : 4*(x^2+y^2+z^2) ≤ (r^2+2*r)^2+3) :
    -(1/2+r/2)*t ≤ a*x+b*y+c*z := by
  let f := 3*(a*x+b*y+c*z)-t*(x+y+z)
  have h1 : 0 ≤ 3*(x^2+y^2+z^2)-(x+y+z)^2 := by
    linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  have h2 : 3*(x^2+y^2+z^2)-(x+y+z)^2 ≤ (r^2+3*r)^2/2 := by
    linarith only [hg,congrArg (fun k => k^2) hm]
  have hx : f^2 ≤ (3*(a^2+b^2+c^2)-t^2)*(3*(x^2+y^2+z^2)-(x+y+z)^2) := by
    unfold f
    rw [← hs]
    linarith only [sq_nonneg ((a-b)*(x-z)-(a-c)*(x-y))]
  have hv : f^2 ≤ (t*(r^2+3*r)/2)^2 := by
    apply hx.trans
    have hw : 3*(a^2+b^2+c^2)-t^2 ≤ t^2/2 := by linarith only [hd]
    exact (mul_le_mul hw h2 h1 (by positivity)).trans_eq (by ring)
  have hu := le_of_sq_le_sq (show (-f)^2 ≤ (t*(r^2+3*r)/2)^2 by rw [neg_sq]; exact hv)
    (by positivity)
  unfold f at hu
  linarith only [hu,congrArg (fun x => t*x) hm]

end Spring

end Kondo
