module

public import Kondo.LegCap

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

def pack (G : Finset T → Op V) (U : Finset T) := ∑ S ∈ U.powerset, G S

def pin (G : Finset T → Op V) (i : T) (S : Finset T) :=
  if i ∈ S then 0 else G (insert i S)

/-- A family with a distinguished insertion. Terms split in the indicated order
whenever the last group is independent of the rest and avoids the insertion. -/
structure Marked (N : T → Finset T) (w : T → ℝ) (X G : Finset T → Op V)
    (R : Finset T) (b : ℝ) : Prop where
  pos : 0 ≤ b
  bound : ∀ S, Cap (G S) (b * ∏ i ∈ S, w i)
  split : ∀ S Y, Disjoint R Y → (∀ j ∈ S, Disjoint (N j) Y) →
    G (S ∪ Y) = G S * X Y

structure Pieces (N : T → Finset T) (w : T → ℝ) (X : Finset T → Op V) : Prop where
  self : ∀ i, i ∈ N i
  symm : ∀ i j, i ∈ N j → j ∈ N i
  nil : X ∅ = 1
  start : Marked N w X X ∅ 1

omit [Fintype V] in
theorem pack_insert (G : Finset T → Op V) (h : i ∉ U) :
    pack G (insert i U) = pack G U + pack (pin G i) U := by
  unfold pack
  rw [sum_powerset_insert h]
  congr 1
  exact sum_congr rfl fun S hS =>
    (ite_eq_right (fun hi : i ∈ S => h (mem_powerset.mp hS hi))).symm

omit [Fintype V] in
theorem pack_erase (G : Finset T → Op V) (h : i ∈ U) :
    pack G U = pack G (U.erase i) + pack (pin G i) (U.erase i) := by
  simpa [insert_erase h] using pack_insert G (notMem_erase i U)

theorem Marked.free (h : Marked N w X G R b) (hr : Disjoint R U) :
    pack G U = G ∅ * pack X U := by
  rw [pack,pack,Finset.mul_sum]
  refine sum_congr rfl fun Y hY => ?_
  simpa using h.split ∅ Y (hr.mono_right (mem_powerset.mp hY)) (by simp)

theorem Marked.next (h : Marked N w X G R b) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ j, j ∈ N j) (i : T) :
    Marked N w X (pin G i) (R ∪ N i) (b * w i) := by
  refine ⟨mul_nonneg h.pos (hw _),fun S => ?_,fun S Y hr hy => ?_⟩
  · unfold pin
    split
    · exact Cap.zero.mono (mul_nonneg (mul_nonneg h.pos (hw _))
        (prod_nonneg fun j _ => hw j))
    · rename_i hi
      simpa [prod_insert hi,mul_assoc] using h.bound (insert i S)
  · obtain ⟨hr,hi⟩ := disjoint_union_left.mp hr
    have hiy := disjoint_left.mp hi (hs i)
    simp only [pin,mem_union,hiy,or_false]
    split
    · rw [zero_mul]
    · rw [← insert_union]
      exact h.split _ _ hr (by
        intro j hj
        rcases mem_insert.mp hj with rfl|hj
        · exact hi
        · exact hy j hj)

theorem Pieces.single (h : Pieces N w X) (hw : ∀ j, 0 ≤ w j) (i : T) :
    Marked N w X (pin X i) (N i) (w i) := by
  simpa using h.start.next hw h.self i

end Polymer

end Kondo
