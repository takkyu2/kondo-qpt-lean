module

public import Kondo.PairSites

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pairing

open Plane

variable {L : ℕ} {g u a k ε : ℝ} {d : Axis}
  {I D V : Type} [Fintype I] [Fintype D] [Fintype V] {p : I → V} {q : D → V}

def left (L : ℕ) (d : Axis) (x : Pt) (s : Finset Pt) (y : Bool × ↥s) :=
  honeyMod L (edge d x (y.1,y.2.val))

def right (L : ℕ) (c : Bool) (t : Finset Pt) (j : ↥t) := honeyMod L (c,j.val)

theorem left_inj (d : Axis) (x : Pt) (s : Finset Pt) :
    ∀ᶠ L in atTop, Function.Injective (left L d x s) := by
  exact spread (p := fun y : Bool × ↥s => edge d x (y.1,y.2.val)) (by
    rintro ⟨a,i⟩ ⟨b,j⟩ he
    obtain ⟨ha,hb⟩ := Prod.mk.inj ((edge_inj d x) he)
    exact Prod.ext ha (Subtype.ext hb))

theorem right_inj (c : Bool) (t : Finset Pt) :
    ∀ᶠ L in atTop, Function.Injective (right L c t) :=
  spread (p := fun j : ↥t => (c,j.val)) fun _ _ he => Subtype.ext (Prod.mk.inj he).2

end Pairing

end Kondo
