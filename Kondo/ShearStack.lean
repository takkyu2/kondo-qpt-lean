module

public import Kondo.ShearSplit

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology Set NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi

variable {I A T : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype T]

variable [DecidableEq T] {U : T → Matrix I I ℝ} {w v t : T → ℝ} {i : T}

omit [Fintype T] in
theorem Exterior.whole (h : Exterior U) (Z : Finset T → Duo I)
    (hz : Z ∅ = 1)
    (hs : ∀ j s, j ∉ s → Z (insert j s) = duoTag U w v j * Z s)
    {s : Finset T} (hi : i ∉ s) :
    Commute (link U t i) (Z s) := by
  induction s using Finset.induction_on with
  | empty => rw [hz]; exact Commute.one_right _
  | @insert j s hj ih =>
    rw [hs j s hj]
    rw [Finset.mem_insert,not_or] at hi
    exact (h.sep hi.1).mul_right (ih hi.2)

omit [Fintype T] in
theorem Exterior.step (h : Exterior U) (Z : Finset T → Duo I)
    (hz : Z ∅ = 1)
    (hs : ∀ j s, j ∉ s → Z (insert j s) = duoTag U w v j * Z s)
    {s : Finset T} (hi : i ∉ s) :
    (exp (∑ j ∈ insert i s, link U t j))ᵀ * Z (insert i s) * exp (∑ j ∈ insert i s, link U t j) =
    ((exp (link U t i))ᵀ * duoTag U w v i * exp (link U t i)) *
      ((exp (∑ j ∈ s, link U t j))ᵀ * Z s * exp (∑ j ∈ s, link U t j)) := by
  have h1 : Commute (link U t i) (∑ j ∈ s, link U t j) :=
    Commute.sum_right _ _ _ fun j _ => h.comm _ _
  rw [Finset.sum_insert hi,Matrix.exp_add_of_commute _ _ h1,hs i s hi]
  apply stack h1.exp_left.exp_right _ _ (h.whole Z hz hs hi).exp_left
  · rw [← Matrix.exp_transpose,Matrix.transpose_sum]
    exact (Commute.sum_right _ _ _ fun j hj =>
      (h.trans (show j ≠ i by rintro rfl; contradiction)).symm).exp_left.exp_right
  · rw [← Matrix.exp_transpose,Matrix.transpose_sum]
    exact (Commute.sum_left _ _ _ fun j hj =>
      h.sep_trans (show j ≠ i by rintro rfl; contradiction)).exp_left

end Pulse

end Kondo
