module

public import Kondo.QuadExp

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

/-- Second-order comparison against an exponential times another path. -/
theorem compare {P Q : ℝ → ℝ} {A B C Y Z c : ℝ} (h : Quad P A B C) (k : Quad Q A Y Z)
    (hq : ∀ s, 0 ≤ Q s) (he : ∀ s : ℝ, P s ≤ Real.exp (c*s^2) * Q s) :
    C ≤ c * A + Z := by
  have hh := (power_two (c := c)).mul h
  have hu := (const (-1:ℝ)).mul k
  have hd := hh.add hu
  simp only [one_mul,zero_mul,add_zero,neg_one_mul,add_neg_cancel] at hd
  have h0 : ∀ᶠ s in 𝓝 (0:ℝ), c*s^2 ≤ 1 :=
    (show Continuous (fun s : ℝ => c*s^2) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num))
  have hc := hd.critical (h0.mono fun s hs => by
    simp only [← sub_eq_add_neg,sub_nonpos]
    exact pay (he s) (hq s) hs)
  linarith

end Quad

end Pulse

end Kondo
