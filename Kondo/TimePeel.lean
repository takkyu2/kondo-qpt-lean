module

public import Kondo.TimeJoin
public import Kondo.TimeReplace
public import Kondo.TimePath
public import Kondo.TimeCenter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T D V : Type} [DecidableEq T] [DecidableEq D] [Fintype D] [Fintype V]
  {o : T → ℕ} {C : T → D → ℝ → Op V} {w : T → ℝ}
  {A : Finset T} {i : T} {S R : Finset (T × D × D)}

def partialTerm (o : T → ℕ) (C : T → D → ℝ → Op V) (w : T → ℝ)
    (S : Finset (Branch T D)) (A : Finset T) :=
  (∏ i ∈ roots S ∪ A, w i) •
    mixedTerm o (part C Prod.fst S A) (part C Prod.snd S A) (roots S ∪ A)

theorem partial_sum (o : T → ℕ) (hc : ∀ i d, Continuous (C i d)) (w : T → ℝ)
    (S : Finset (Branch T D)) (A : Finset T) (hs : distinct S) (hi : i ∉ roots S)
    (ha : i ∉ A) :
    ∑ d : D × D, partialTerm o C w (insert (i,d) S) A = partialTerm o C w S (insert i A) := by
  simp only [partialTerm,part_add hs hi ha,part_new,roots_insert,insert_union,union_insert]
  rw [← Finset.smul_sum]
  congr 1
  exact mixed_replace o (mem_insert_self _ _) (part_cont hc _ _ _) (part_cont hc _ _ _) (hc i)

variable [Fintype T]

theorem path_sum (o : T → ℕ) (hc : ∀ i d, Continuous (C i d)) (w : T → ℝ) :
    (∑ S, if distinct S then partialTerm o C w S ∅ else 0) =
      assemble o (total C) w := by
  rw [resolve (partialTerm o C w)
    (fun S A hs _ _ hi ha => partial_sum o hc w S A hs hi ha),assemble]
  refine sum_congr rfl fun A _ => ?_
  simp only [partialTerm,roots,image_empty,empty_union,mixedTerm]
  rw [ordered_congr (D := total C) o A (fun i hi => by simp [part,hi]),
    ordered_congr (C := part C Prod.snd _ _) (D := total C) o A (fun i hi => by simp [part,hi])]

end Polymer

end Kondo
