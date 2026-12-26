module

public import Kondo.TimeTree
public import Kondo.TimePeel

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

variable [Fintype T]

theorem branch_line (o : T → ℕ) (hc : ∀ i d, Continuous (C i d)) (w : T → ℝ) (s : ℝ) :
    line (branchTerm o C w) univ s = assemble o (total C) (s • w) := by
  rw [line,branch_scale,pack,powerset_univ,← path_sum o hc]
  refine sum_congr rfl fun S _ => ?_
  simp [branchTerm,partialTerm,show ∀ p : D × D → D, part C p S ∅ = chosen C p S by
    intro p; funext i; simp [part]]

omit [Fintype D] [DecidableEq D] in
theorem assemble_sym (o : T → ℕ) (F : T → ℝ → Op V) (w : T → ℝ) :
    (assemble o F w)ᵀ = assemble o F w := by
  simp [assemble,transpose_sum,mixedTerm]

theorem branch_first (o : T → ℕ) (hc : ∀ i d, Continuous (C i d)) (w : T → ℝ) :
    first (branchTerm o C w) univ =
      ∑ i, w i • mixedTerm o (total C) (total C) {i} := by
  rw [first,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have hs : distinct (∅ : Finset (Branch T D)) := by simp [distinct]
  have h := partial_sum o hc w ∅ ∅ hs (i := i) (by simp [roots]) (by simp)
  calc
    _ = ∑ d : D × D, partialTerm o C w {(i,d)} ∅ := by
      refine sum_congr rfl fun d _ => ?_
      simp [branchTerm,partialTerm,distinct,show ∀ p : D × D → D,
        part C p {(i,d)} ∅ = chosen C p {(i,d)} by intro p; funext j; simp [part]]
    _ = partialTerm o C w ∅ {i} := h
    _ = _ := by
      simp only [partialTerm,roots,image_empty,empty_union,prod_singleton,mixedTerm]
      rw [ordered_congr (D := total C) o {i} (fun j hj => by simp [part,hj]),
        ordered_congr (C := part C Prod.snd _ _) (D := total C) o {i} (fun j hj => by simp [part,hj])]

end Polymer

end Kondo
