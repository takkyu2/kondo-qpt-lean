module

public import Kondo.TimeFiber

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Polymer

open Kondo.Flow

variable {T W : Type} [DecidableEq T] [DecidableEq W]
  {S R : Finset (T × W)} {A : Finset T} {i : T}

variable [Fintype T] [Fintype W] {B : Type} [AddCommMonoid B]

theorem peel (G : Finset (T × W) → Finset T → B)
    (step : ∀ (S : Finset (T × W)) (A : Finset T), distinct S → Disjoint (roots S) A →
      ∀ i ∉ roots S, i ∉ A → ∑ d : W, G (insert (i,d) S) A = G S (insert i A))
    (A : Finset T) (S : Finset (T × W)) (hs : distinct S) (hr : Disjoint (roots S) A) :
    ∑ R ∈ lifts W A, G (S ∪ R) ∅ = G S A := by
  induction A using Finset.induction_on generalizing S with
  | empty =>
    have h : lifts W (∅ : Finset T) = {∅} := by
      ext R
      simp only [mem_lifts,mem_singleton,roots,image_eq_empty]
      exact ⟨And.right,fun he => ⟨by simp [he,distinct],he⟩⟩
    simp [h]
  | @insert i A hi ih =>
    obtain ⟨h1,h2⟩ := disjoint_insert_right.mp hr
    rw [lift_sum _ hi,← step S A hs h2 i h1 hi]
    refine sum_congr rfl fun d _ => ?_
    have hrd : Disjoint (roots (insert (i,d) S)) A := by
      rw [roots_insert]
      exact disjoint_insert_left.mpr ⟨hi,h2⟩
    simpa only [insert_union,union_insert] using ih _ (hs.add h1 d) hrd

theorem resolve (G : Finset (T × W) → Finset T → B)
    (step : ∀ (S : Finset (T × W)) (A : Finset T), distinct S → Disjoint (roots S) A →
      ∀ i ∉ roots S, i ∉ A → ∑ d : W, G (insert (i,d) S) A = G S (insert i A)) :
    (∑ S, if distinct S then G S ∅ else 0) = ∑ A, G ∅ A := by
  rw [← sum_filter,← sum_fiberwise _ roots]
  refine sum_congr rfl fun A _ => ?_
  rw [filter_filter]
  simpa only [lifts,empty_union] using
    peel G step A ∅ (by simp [distinct]) (by simp [roots])

end Polymer

end Kondo
