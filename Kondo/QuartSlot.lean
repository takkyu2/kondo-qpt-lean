module

public import Kondo.QuartDress

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas.Hub

open Kondo.Flow

open Kondo.Wick Kondo.Gas

variable {I X : Type} {G : List I → ℝ} {u : ℝ} {J : X → Dir → ℝ}
  {F L : X → X → ℝ} {φ : X → ℝ} {s : List X} {A : Series X}

theorem dressed_slot (hs : Surface s) (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
    (u : ℝ) : PhysicalSlot J φ (series s J φ F L u) := by
  intro x f
  have h : SkewState (sumState s J φ F L) :=
    (input J φ).skew_build _ (mixed_skew F L) s
  have he := sum_used (J := J) (φ := φ) (F := F) (L := L) hs x f
  unfold series
  rw [LinearMap.comp_apply,he,map_add,map_smul,LinearMap.comp_apply]
  simp only [vertexOp,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,move,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,dress_pair _ _ _ (h _)]

end Gas.Hub

end Kondo
