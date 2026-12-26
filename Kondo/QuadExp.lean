module

public import Kondo.QuadLimit
public import Kondo.QuadPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

namespace Quad

theorem gaussian {P : ℝ → ℝ} {A B C c : ℝ} (h : Quad P A B C)
    (hA : 0 ≤ A) (he : ∀ s : ℝ, P s ≤ Real.exp (c*s^2) * A) :
    C ≤ c * A := by
  have hh := (power_two (c := c)).mul h
  simp only [one_mul,zero_mul,add_zero] at hh
  have h0 : ∀ᶠ s in 𝓝 (0:ℝ), c*s^2 ≤ 1 :=
    (show Continuous (fun s : ℝ => c*s^2) by fun_prop).continuousAt.eventually
      (ge_mem_nhds (by norm_num))
  have hc := hh.critical (h0.mono fun s hs => pay (he s) hA hs)
  linarith

end Quad

end Pulse

end Kondo
