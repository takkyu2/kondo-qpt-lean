module

public import Kondo.GasOrder
public import Kondo.EdgePower

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {V : Type} [Fintype V] {M P D Y : Op V} {a b t : ℝ}

open Pulse

def axis (L : Levels M) (v : Config V → ℝ) := L.Uᵀ *ᵥ v

theorem axis_dot (L : Levels M) (u v : Config V → ℝ) :
    u ⬝ᵥ v = axis L u ⬝ᵥ axis L v := by
  unfold axis
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec,L.right,
    one_mulVec]

theorem axis_form (L : Levels M) (v : Config V → ℝ) {f : Config V → ℝ}
    (hf : L.rep P = diagonal f) :
    v ⬝ᵥ P *ᵥ v = ∑ i, f i * (axis L v i)^2 := by
  have hx : axis L (P *ᵥ v) = diagonal f *ᵥ axis L v := by
    rw [← hf,L.rep_eq,axis,axis,mulVec_mulVec,mulVec_mulVec,mul_assoc,mul_assoc,L.right,
      mul_one]
  rw [axis_dot L v,hx,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal]
  ring

theorem rep_exponential (L : Levels M) :
    L.rep (exp M) = diagonal (fun i => Real.exp (L.e i)) := by
  simpa [slabHeat] using rep_exp L (-1)

theorem axis_back (L : Levels M) (v : Config V → ℝ) : axis L (L.U *ᵥ v) = v := by
  rw [axis,mulVec_mulVec,L.left,one_mulVec]

end Polymer

end Kondo
