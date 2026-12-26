module

public import Kondo.Transfer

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

def step (d : Axis) : Pt := (if d = 1 then 1 else 0, if d = 2 then 1 else 0)

def edge (d : Axis) (x : Pt) (y : Bool × Pt) : Site :=
  (y.1,x+y.2 + if y.1 then 0 else step d)

theorem edge_inj (d : Axis) (x : Pt) : Function.Injective (edge d x) := by
  rintro ⟨s,i⟩ ⟨t,j⟩
  simp only [edge,Prod.mk.injEq]
  rintro ⟨rfl,h⟩
  exact ⟨rfl,add_left_cancel (add_right_cancel h)⟩

theorem fold_edge (L : ℕ) (d : Axis) (x y : Pt) (s : Bool) :
    honeyStep (honeyMod L (edge d x (s,y))) d =
      honeyMod L (edge d x (!s,y)) := by
  cases s <;> fin_cases d <;> simp [edge,step,honeyMod,honeyStep]

theorem spread {p : I → Site} (hp : Function.Injective p) :
    ∀ᶠ L in atTop, Function.Injective (honeyMod L ∘ p) := by
  filter_upwards [eventually_injective honey_separates (univ.image p)] with L h
  exact fun i j he => hp (h (mem_image_of_mem p (mem_univ _)) (mem_image_of_mem p (mem_univ _)) he)

end Pairing

end Kondo
