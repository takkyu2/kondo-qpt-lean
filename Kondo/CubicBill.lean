module

public import Kondo.CubicTimeScale
public import Kondo.CubicBox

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

theorem screen_bill (hm : 10^64 ≤ m) : τ (bill (@screen m)) ≤ 0.0000203 := by
  have he (k : Cube m) : bill screen k ≤ 0.4 * screen k + 42*(screen k*(Q k)⁻¹) := by
    rw [bill]
    split
    · next hk => subst k; norm_num [screen]
    exact le_of_eq (by ring)
  have hh := div_le_div_of_nonneg_right (sum_le_sum (s := univ) fun k _ => he k) (volume m).le
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,add_div,mul_div_assoc,mul_div_assoc] at hh
  apply hh.trans
  have hm' := screen_mean hm
  have ht := screen_inv hm
  unfold tail at ht
  unfold τ screen at *
  linarith only [hm',ht]

end Cubic

end Kondo
