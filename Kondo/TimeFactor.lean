module

public import Kondo.TimeSpace
public import Kondo.TimeSlope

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

namespace Cloud

variable (F : Cloud T D V)

omit [Fintype D] [DecidableEq D] in
theorem restrict_mixed (h : distinct R) (hs : S ⊆ R) :
    mixedTerm o (chosen F.path Prod.fst R) (chosen F.path Prod.snd R) (roots S) =
    mixedTerm o (chosen F.path Prod.fst S) (chosen F.path Prod.snd S) (roots S) := by
  rw [mixedTerm,mixedTerm,F.restrict h hs,F.restrict h hs]

omit [Fintype D] in
theorem tree_split (ho : Function.Injective o) (w : T → ℝ) (hf : F.far S R) :
    branchTerm o F.path w (S ∪ R) = branchTerm o F.path w S * branchTerm o F.path w R := by
  rw [branchTerm,branchTerm,branchTerm]
  by_cases h : distinct (S ∪ R)
  · obtain ⟨hs,hr⟩ := (F.far_distinct hf).mp h
    have h1 := F.split_paths hf h Prod.fst Prod.fst (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
    have h2 := F.split_paths hf h Prod.snd Prod.snd (fun _ => Or.inr rfl) (fun _ => Or.inr rfl)
    have h3 := F.split_paths hf h Prod.snd Prod.fst (fun _ => Or.inr rfl) (fun _ => Or.inl rfl)
    have h4 := mixed_split ho (chosen_cont F.cont Prod.fst (S ∪ R))
      (chosen_cont F.cont Prod.snd (S ∪ R)) (F.far_roots hf)
      (fun i hi j hj x y => (h1 i hi j hj x y).1)
      (fun i hi j hj x y => (h2 i hi j hj x y).1)
      (fun i hi j hj x y => (h3 i hi j hj x y).2)
    rw [ite_eq_left h,ite_eq_left hs,ite_eq_left hr,show roots (S ∪ R) = roots S ∪ roots R
      from image_union _ _,prod_union (F.far_roots hf),h4,
      F.restrict_mixed h subset_union_left,F.restrict_mixed h subset_union_right,
      smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [ite_eq_right h]
    rw [F.far_distinct hf] at h
    by_cases hs : distinct S
    · rw [ite_eq_right (show ¬ distinct R from fun hr => h ⟨hs,hr⟩),mul_zero]
    rw [ite_eq_right hs,zero_mul]

variable [Fintype T]

theorem pieces (ho : Function.Injective o) (w : T → ℝ) :
    Pieces F.mask (F.charge w) (branchTerm o F.path w) := by
  refine ⟨fun x => ?_,fun x y h => ?_,branch_zero _ _ _,
    zero_le_one,fun S => ?_,fun S R _ h => F.tree_split ho w (F.mask_far h)⟩
  · exact F.mem_mask.mpr (fun h => disjoint_left.mp h (F.root x) (F.root x))
  · exact F.mem_mask.mpr (fun g => F.mem_mask.mp h g.symm)
  · rw [one_mul]
    exact F.tree_bound _ _ _

theorem price (ho : Function.Injective o) {q : Branch T D → ℝ} (w : T → ℝ)
    (d : Dilute F.mask (F.charge w) q) {k : ℝ} (hk : penalty F.mask q univ ≤ k) :
    Below (exp (∑ i, w i • mixedTerm o (total F.path) (total F.path) {i}))
      (Real.exp k • assemble o (total F.path) w) :=
  gas_expanded F.cont (F.pieces ho w) d hk

end Cloud

end Polymer

end Kondo
