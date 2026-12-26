module

public import Kondo.TimeFiber
public import Kondo.TimeEven
public import Kondo.TimeBound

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

abbrev Branch (T D : Type) := T × D × D

def total (C : T → D → ℝ → Op V) (i : T) (s : ℝ) := ∑ d, C i d s

def chosen (C : T → D → ℝ → Op V) (p : D × D → D) (S : Finset (Branch T D))
    (i : T) (s : ℝ) := ∑ x ∈ S, if x.1 = i then C i (p x.2) s else 0

def part (C : T → D → ℝ → Op V) (p : D × D → D) (S : Finset (Branch T D)) (A : Finset T)
    (i : T) : ℝ → Op V := if i ∈ A then total C i else chosen C p S i

omit [DecidableEq D] [Fintype D] [Fintype V] in
theorem chosen_eq (hs : distinct S) {x : Branch T D} (hx : x ∈ S)
    (C : T → D → ℝ → Op V) (p : D × D → D) :
    chosen C p S x.1 = C x.1 (p x.2) := by
  funext s
  exact (sum_eq_single_of_mem x hx (f := fun y : Branch T D =>
    if y.1 = x.1 then C x.1 (p y.2) s else 0)
    (fun y hy hn => ite_eq_right fun he => hn (hs hy hx he))).trans (ite_eq_left rfl)

omit [Fintype V] in
theorem part_add (hs : distinct S) (hi : i ∉ roots S) (ha : i ∉ A)
    (C : T → D → ℝ → Op V) (p : D × D → D) (d : D × D) :
    part C p (insert (i,d) S) A = Function.update (part C p S A) i (C i (p d)) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [part,ite_eq_right ha,Function.update_self]
    exact chosen_eq (hs.add hi d) (mem_insert_self (i,d) S) C p
  · rw [Function.update_of_ne h,part,part]
    split
    · rfl
    funext s
    simp [chosen,sum_insert (root_none hi d),Ne.symm h]

omit [DecidableEq D] [Fintype V] in
theorem part_new (C : T → D → ℝ → Op V) (p : D × D → D) (S : Finset (Branch T D)) :
    part C p S (insert i A) = Function.update (part C p S A) i (total C i) := by
  funext j
  by_cases h : j = i
  · simp [part,h]
  simp [part,h]

omit [DecidableEq D] [Fintype D] [Fintype V] in
theorem chosen_cont (hc : ∀ i d, Continuous (C i d)) (p : D × D → D) (S : Finset (Branch T D))
    (i : T) : Continuous (chosen C p S i) := by
  unfold chosen
  refine continuous_finsetSum _ fun x _ => ?_
  by_cases h : x.1 = i
  · simpa [h] using hc i (p x.2)
  simp [h,continuous_const]

omit [DecidableEq D] [Fintype V] in
theorem part_cont (hc : ∀ i d, Continuous (C i d)) (p : D × D → D) (S : Finset (Branch T D))
    (A : Finset T) (i : T) : Continuous (part C p S A i) := by
  unfold part
  split
  · exact continuous_finsetSum _ fun d _ => hc i d
  · exact chosen_cont hc _ _ _

end Polymer

end Kondo
