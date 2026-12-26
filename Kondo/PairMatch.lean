module

public import Kondo.HoneyMixed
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

def hop (d : Axis) (i : Honey L) := honeyStep i d

def arrow (d : Axis) (v : Honey L → ℝ) (x : Honey L × Honey L) :=
  if hop d x.1 = x.2 then honeyColor x.1 * v x.1 else 0

theorem hop_edge (i : Honey L) (d : Axis) : honeyJ L i (hop d i) = 1 :=
  bonds_at _ _ _ (honey_inj _) _

theorem hop_inv (d : Axis) (i j : Honey L) : hop d i = j ↔ hop d j = i := by
  constructor <;> rintro rfl <;> exact honey_mirror _ _

variable {v : Honey L → ℝ}

theorem arrow_skew (hv : ∀ i, v (hop d i) = v i) : Arrows.Skew (arrow d v) := by
  intro i j
  by_cases h : hop d i = j
  · subst j
    simp [arrow,show hop d (hop d i) = i from honey_mirror _ _,
      show honeyColor (hop d i) = -honeyColor i from honey_bipartite i d,hv]
  simp [arrow,h,mt (hop_inv d i j).mpr h]

theorem source (d : Axis) (v : Honey L → ℝ) :
    Arrows.source (honeyJ L) honeyColor (arrow d v) = v := by
  funext i
  simp [Arrows.source,arrow,mul_ite,hop_edge,← mul_assoc,(honey_bip L).1]

theorem cost (d : Axis) (v : Honey L → ℝ) :
    Arrows.cost (honeyJ L) (arrow d v) = ∑ i, (v i)^2 := by
  refine sum_congr rfl fun i _ => ?_
  simp [Arrows.row,arrow,mul_ite,ite_pow,hop_edge,mul_pow,pow_two (honeyColor i),(honey_bip L).1]

end Pairing

end Kondo
