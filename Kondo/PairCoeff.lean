module

public import Kondo.HoneyMixed
public import Kondo.Transfer

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

def amp (a : ℝ) := Real.sqrt (645120/a^3)

theorem amp_nn (a : ℝ) : 0 ≤ amp a := Real.sqrt_nonneg _

theorem rate_price (ha : 0 < a) (hl : a ≤ 1/256) : a*Probe.rate a ≤ 1/a := by
  unfold Probe.rate
  field_simp
  nlinarith

theorem combine_cost {x y P : ℝ} (hg : 0 < g) (ha : 0 < a) (hl : a ≤ 1/512)
    (hP : 0 ≤ P)
    (hx : x^2 ≤ 2520*(2*a)*Probe.rate (2*a)*g^2 * P + ε)
    (hy : y^2 ≤ 2520*a*Probe.rate a*g^2 * P + ε) :
    (8/(a*g)*(x-y))^2 ≤ (amp a)^2 * P + (256/(a*g)^2)*ε := by
  have hc : ∀ b, b*Probe.rate b ≤ 1/a → 2520*b*Probe.rate b*g^2 * P + ε ≤
      2520/a*g^2 * P + ε := by
    intro b hb
    linear_combination (2520*g^2*P) * hb
  have hh := Plane.sq_sub x y _ (hx.trans (hc _ ((rate_price (by positivity : 0 < 2*a)
    (by linarith)).trans (one_div_le_one_div_of_le ha (by linarith)))))
    (hy.trans (hc _ (rate_price ha (by linarith))))
  rw [mul_pow,amp,Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (8/(a*g)))).trans_eq ?_
  field_simp
  ring

end Pairing

end Kondo
