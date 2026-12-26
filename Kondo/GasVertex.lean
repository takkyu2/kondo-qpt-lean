module

public import Kondo.GasBuild
public import Kondo.GasTag
public import Kondo.GasMix

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

open Kondo.Wick

variable {X P I M : Type}

abbrev Obs (X : Type) := Test X Mark
abbrev Series (X : Type) := State X Mark (Mix X)

def dart (x : X) (p : Tag) (s : Bool) : Mix X × Mix X :=
  (whole (true,x,flip p s),whole (false,x,s))

def input (J : X → Dir → ℝ) (φ : X → ℝ) : Data X Mark (Mix X) Vertex where
  mark m := m.map Prod.fst
  fork x m := m.map fun a => dart x (axis a.1) a.2
  amp x m := match m with
    | none => φ x
    | some (a,s) => J x a * sg (axis a) s

variable (J : X → Dir → ℝ) (φ : X → ℝ) (F L : X → X → ℝ)
  (A : Series X) (x : X) (f : Obs X)

def vertexOp (J : X → Dir → ℝ) (x : X) : Step X Mark (Mix X) :=
  ∑ a, ∑ s : Bool, (J x a * sg (axis a) s) • move x (some a)
    (prependPair (some (dart x (axis a) s)))

theorem input_put :
    (input J φ).put x A f = φ x • A (addAt x none f) + vertexOp J x A f := by
  rw [Data.put_at,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [vertexOp,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem input_link (y : Mix X) :
    (input J φ).link (mixed F L) y x = (input J 0).link (mixed F L) y x := by
  apply LinearMap.ext
  intro B
  apply LinearMap.ext
  intro t
  rw [Data.link_at,Data.link_at,Fintype.sum_option,Fintype.sum_option]
  simp [input,hit]

theorem vertex_at (w : List (Mix X)) :
    vertexOp J x A f w = ∑ a, J x a * ∑ s : Bool, sg (axis a) s *
      A (addAt x (some a) f) (whole (true,x,flip (axis a) s)::whole (false,x,s)::w) := by
  simp only [vertexOp,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,← mul_assoc]
  rfl

end Gas

end Kondo
