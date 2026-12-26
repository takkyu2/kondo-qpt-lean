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

def response (L : Levels A) (a : ℝ) (M : Op V) :=
  changeBasis L (Matrix.of fun j i => tilt (a*(L.e j-L.e i)) (L.rep M j i))

theorem response_col (L : Levels A) (a : ℝ) (M : Op V) (i j : Config V) :
    L.rep (response L a M) j i = tilt (a*(L.e j-L.e i)) (L.rep M j i) := by
  rw [response,entry_change,Matrix.of_apply]

theorem col_symm (L : Levels A) (i : Config V) (h : Xᵀ = X) (N : Op V) :
    column L i (X*N) = ∑ j, L.rep X j i * L.rep N j i := by
  simpa only [h] using col_prod L i X N

theorem col_both (L : Levels A) (i : Config V) (h : Xᵀ = X) (N : Op V) :
    column L i (Nᵀ*X) = column L i (X*N) := by
  rw [col_symm L i h N,col_prod]
  exact sum_congr rfl fun _ _ => mul_comm _ _

end Pulse

end Kondo
