module

public import Kondo.GroundEntries
public import Kondo.GroundTilt

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

theorem gap_response (L : Levels A) (hi : L.e i = minEnergy A)
    (ha : 0 < a) (hx : Xᵀ = X) (M : Op V) :
    let N := response L a M
    2*column L i (X*M) - a*column L i (Mᵀ * comm A M) ≤
    column L i (X*X)/2 + 2*column L i (X*N) +
        column L i (Nᵀ*N) - column L i (Nᵀ * anchor A a (minEnergy A) * N) := by
  dsimp only
  rw [col_symm L i hx M,col_energy,col_symm L i hx X,col_symm L i hx (response L a M),
    col_prod,anchor_col,← hi]
  simp only [Finset.mul_sum,sum_div,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  have hl : L.e i ≤ L.e j := by rw [hi,L.eq_min,L.avg_energy];exact L.bottom_le j
  have hb := residual_le (mul_nonneg ha.le (sub_nonneg.mpr hl)) (L.rep X j i) (L.rep M j i)
  rw [response_col]
  linarith only [hb]

end Pulse

end Kondo
