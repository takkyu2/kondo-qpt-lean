module

public import Kondo.DimResult
public import Kondo.ModeTotal

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Infra

open Readout Real

variable {V : Type} [Fintype V] {K U : V → V → ℝ} {η e : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {D N C δ q d m r x y z : ℝ}

theorem root_compare {c I : ℝ} (hc : 0 ≤ c) (hC : c ≤ C) (hI : I ≤ 2*√c) :
    c-√c*I ≤ C-√C*I := by
  have hm := sub_nonneg.mpr (Real.sqrt_le_sqrt hC)
  have hs := Real.sq_sqrt hc
  have ht := Real.sq_sqrt (hc.trans hC)
  nlinarith only [mul_le_mul_of_nonneg_left hI hm,hs,ht,sq_nonneg (√C-√c)]

theorem base (hD : offMass K/N = D)
    (hC : offMoment K η ω/N = D*C) (hn : 0 < N)
    (hp : 0 < D) (hx : offMass K/12+0.000037*N ≤ offMoment K η ω) :
    1/12+0.000037/D ≤ C := by
  rw [(div_eq_iff hn.ne').mp hC,(div_eq_iff hn.ne').mp hD] at hx
  have hy : D/12+0.000037 ≤ D*C := (mul_le_mul_iff_left₀ hn).mp (by linarith)
  field_simp
  linarith

end Infra

end Kondo
