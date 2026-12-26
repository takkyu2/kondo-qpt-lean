module

public import Kondo.TimeSign
public import Kondo.SliceFlow

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Pulse Kondo.Flow MeasureTheory

variable {T : Type} [DecidableEq T] {o : T → ℕ} {S R : Finset T} {i : T}
variable {V : Type} [Fintype V] {C D : T → ℝ → Op V} {X : Op V}

open Choi Fold

variable [Fintype T]

def markedBits (S : Finset T) : Bits T := fun i => decide (i ∈ S)

omit [Fintype T] in
theorem mark_flip (hi : i ∈ S) : flip i (markedBits S) = markedBits (S.erase i) := by
  funext j
  by_cases h : j = i
  · subst j
    rw [flip_here]
    simp [markedBits,hi]
  · rw [flip_there h]
    simp [markedBits,h]

theorem bit_order (o : T → ℕ) (S : Finset T) (i : T) :
    before o i (markedBits S) = lead o S i := by
  rw [before,lead,← inter_eq_right.mpr (subset_univ S),← prod_ite_mem]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ S <;> simp [markedBits,sig,h,swapSign]

def bitEquiv (T : Type) [Fintype T] [DecidableEq T] : Finset T ≃ Bits T where
  toFun := markedBits
  invFun x := univ.filter (fun i => x i = true)
  left_inv S := by ext; simp [markedBits]
  right_inv x := by funext i; simp [markedBits]

theorem bit_switch (S : Finset T) (w : T → ℝ) :
    switches (markedBits S) w = ∏ i ∈ S, w i := by
  rw [switches]
  simp [markedBits]

end Polymer

end Kondo
