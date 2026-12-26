module

public import Kondo.GroundColumn
public import Kondo.GroundHeat

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse



variable {V : Type} [Fintype V] {A X Y B N D : Op V} {e a d c : ℝ}
    {i : Config V} {ω : Op V →ₗ[ℝ] ℝ}

theorem anchor_col (L : Levels A) (i : Config V) (a e : ℝ) (N : Op V) :
    column L i (Nᵀ * anchor A a e * N) =
      ∑ j, Real.exp (a*(L.e j - e)) * (L.rep N j i)^2 := by
  rw [mul_assoc,col_prod,L.rep_mul,anchor_rep]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.diagonal_mul]
  ring

theorem col_nn (L : Levels A) (i : Config V) (a e : ℝ) (N : Op V) :
    0 ≤ column L i (Nᵀ * anchor A a e * N) := by
  rw [anchor_col]
  exact sum_nonneg fun _ _ => by positivity

theorem col_anchor (L : Levels A) (he : L.e i = e) (a : ℝ) :
    column L i (anchor A a e) = 1 := by
  change L.rep _ _ _ = _
  rw [anchor_rep,diagonal_apply_eq,he,sub_self,mul_zero,Real.exp_zero]

theorem col_one (L : Levels A) (i : Config V) : column L i 1 = 1 := by
  change L.rep _ _ _ = _
  rw [L.rep_one,Matrix.one_apply_eq]

theorem column_state (L : Levels A) (i : Config V) : State (column L i) := by
  have he : column L i = expect (L.U.col i) := LinearMap.ext (fun X => L.sample i X)
  rw [he]
  exact expect_state (unit_nonzero (L.sample_one i))

theorem col_energy (L : Levels A) (i : Config V) (N : Op V) :
    column L i (Nᵀ * comm A N) =
      ∑ j, (L.e j - L.e i) * (L.rep N j i)^2 := by
  rw [col_prod,comm_swap]
  simp only [map_neg,Matrix.neg_apply,L.gap_rep]
  refine sum_congr rfl fun j _ => ?_
  ring

end Pulse

end Kondo
