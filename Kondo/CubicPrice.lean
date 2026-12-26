module

public import Kondo.CubicBill
public import Kondo.CubicSmall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Cubic

open DOS Real
open scoped ComplexConjugate

variable {m n N : ℕ} {d s x y g T : ℝ} {K : Cube m → Cube m → ℝ}
  {w f v : Cube m → ℝ}

theorem price {b u c a : ℝ} (hm : 10^64 ≤ m)
    (hg : 0 < g) (hl : g ≤ 1/2^62) (ha : 0 ≤ a) (hu : a ≤ 1/1400)
    (hc : 0.112 ≤ c)
    (hh : c/2*u ≤ c/2*b + (∑ k : Cube m, bill screen k) +
      (Fintype.card (Cube m) : ℝ)*(2*Cold.err g a)) :
    u ≤ b + 0.000575*(Fintype.card (Cube m) : ℝ) := by
  have hs := screen_bill hm
  rw [τ,div_le_iff₀ (volume m)] at hs
  apply (mul_le_mul_iff_right₀ (show 0 < c/2 by linarith)).mp
  have hv := (volume m).le
  linarith only [hs,hh,hv,mul_le_mul_of_nonneg_right hc hv,
    mul_le_mul_of_nonneg_left (err_bound hg hl ha hu) hv]

end Cubic

end Kondo
