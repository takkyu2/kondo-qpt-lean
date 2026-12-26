module

public import Kondo.TimePath
public import Kondo.GasLine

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

def branchTerm (o : T → ℕ) (C : T → D → ℝ → Op V) (w : T → ℝ) (S : Finset (Branch T D)) :=
  if distinct S then
    (∏ i ∈ roots S, w i) • mixedTerm o (chosen C Prod.fst S) (chosen C Prod.snd S) (roots S)
  else 0

omit [Fintype D] [DecidableEq D] in
theorem branch_zero (o : T → ℕ) (C : T → D → ℝ → Op V) (w : T → ℝ) :
    branchTerm o C w ∅ = 1 := by simp [branchTerm,distinct,roots,mixedTerm]

omit [Fintype D] [DecidableEq D] in
theorem branch_scale (o : T → ℕ) (C : T → D → ℝ → Op V) (w : T → ℝ) (s : ℝ) :
    scale (branchTerm o C w) s = branchTerm o C (s • w) := by
  funext S
  rw [scale,branchTerm,branchTerm]
  split
  · rename_i hs
    have he : (roots S).card = S.card := card_image_of_injOn hs
    simp [Pi.smul_apply,prod_mul_distrib,he,smul_smul]
  · rw [smul_zero]

omit [Fintype D] [DecidableEq D] in
theorem branch_congr {B : T → D → ℝ → Op V} {w' : T → ℝ}
    (h : ∀ x ∈ S, C x.1 x.2.1 = B x.1 x.2.1 ∧
      C x.1 x.2.2 = B x.1 x.2.2 ∧ w x.1 = w' x.1) :
    branchTerm o C w S = branchTerm o B w' S := by
  unfold branchTerm
  split
  · rename_i hs
    have hp : (∏ i ∈ roots S, w i) = ∏ i ∈ roots S, w' i := by
      refine prod_congr rfl fun i hi => ?_
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact (h x hx).2.2
    rw [hp,mixedTerm,mixedTerm]
    congr 2
    · exact congrArg Matrix.transpose (congrFun (ordered_congr o _ (fun i hi => by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        rw [chosen_eq hs hx,chosen_eq hs hx]; exact (h x hx).1)) 0)
    · exact congrFun (ordered_congr o _ (fun i hi => by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
        rw [chosen_eq hs hx,chosen_eq hs hx]; exact (h x hx).2.1)) 0
  · rfl

structure Cloud (T D V : Type) [Fintype V] where
  home : T → V
  area : T → D → Finset V
  path : T → D → ℝ → Op V
  bound : T → D → ℝ
  base : ∀ i d, home i ∈ area i d
  cont : ∀ i d, Continuous (path i d)
  cap : ∀ i d, ∀ s ∈ Set.Icc (0:ℝ) 1, Cap (path i d s) (bound i d)
  apart : ∀ i j d e, Disjoint (area i d) (area j e) → ∀ x y,
    path i d x * path j e y = -(path j e y * path i d x) ∧
    path i d x * (path j e y)ᵀ = -((path j e y)ᵀ * path i d x)

end Polymer

end Kondo
