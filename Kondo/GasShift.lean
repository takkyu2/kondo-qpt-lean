module

public import Kondo.GasMark

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T : Type} [DecidableEq T] {N : T → Finset T} {w q : T → ℝ}
  {R S U : Finset T} {i : T} {b : ℝ}
variable {V : Type} [Fintype V] {X G : Finset T → Op V}

theorem Pieces.comm (p : Pieces N w X) (h : Disjoint (N i) S) :
    X {i} * X S = X S * X {i} := by
  have hs : ∀ j ∈ S, Disjoint (N j) {i} := by
    intro j hj
    exact disjoint_singleton_right.mpr (fun hi => disjoint_left.mp h (p.symm i j hi) hj)
  rw [← p.start.split _ _ (by simp) (by simpa),← p.start.split _ _ (by simp) hs,union_comm]

def shift (X : Finset T → Op V) (i : T) (right : Bool) (S : Finset T) :=
  if right then X S * X {i} else X {i} * X S

theorem Pieces.shifted (p : Pieces N w X) (i : T) (right : Bool) :
    Marked N w X (shift X i right) (N i) (w i) := by
  have hi : Cap (X {i}) (w i) := by simpa using p.start.bound {i}
  refine ⟨hi.1, fun S => ?_, fun S Y hr hy => ?_⟩
  · have hS : Cap (X S) (∏ j ∈ S, w j) := by simpa using p.start.bound S
    cases right
    · exact hi.mul hS
    · simpa [shift,mul_comm (w i)] using hS.mul hi
  · cases right <;> simp [shift,p.start.split S Y (by simp) hy,mul_assoc,p.comm hr]

def drift (X : Finset T → Op V) (i : T) (right : Bool) (S : Finset T) :=
  pin X i S - shift X i right S

theorem Pieces.drifting (p : Pieces N w X) (hw : ∀ j, 0 ≤ w j) (i : T) (r : Bool) :
    Marked N w X (drift X i r) (N i) (2 * w i) := by
  have a := p.single hw i
  have c := p.shifted i r
  refine ⟨mul_nonneg (by norm_num) (hw _),fun S => ?_,fun S Y hr hy => ?_⟩
  · rw [two_mul,add_mul]
    exact (a.bound S).sub (c.bound S)
  · rw [drift,drift,a.split _ _ hr hy,c.split _ _ hr hy,sub_mul]

theorem Pieces.cancel (p : Pieces N w X) (i : T) (r : Bool) : drift X i r ∅ = 0 := by
  simp [drift,shift,pin,p.nil]

theorem drift_pack (X : Finset T → Op V) (i : T) (r : Bool) (U : Finset T) :
    pack (drift X i r) U =
    pack (pin X i) U - (if r then pack X U * X {i} else X {i} * pack X U) := by
  cases r <;> simp [pack,drift,shift,sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]

end Polymer

end Kondo
