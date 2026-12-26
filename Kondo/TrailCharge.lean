module

public import Kondo.TrailCloud

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Growth

open Kondo.Flow Pulse

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ}
  {i j : V} {g u a : ℝ} {n : ℕ} {S R : Finset V} {X : Op V}

open Polymer

variable {T : Type} [Fintype T] [DecidableEq T] {N : T → Finset T} {r : T → ℝ}

omit [DecidableEq T] [Fintype V] in
theorem neighbor_sum {E : T → Finset V} (hn : ∀ i j, j ∈ N i → ¬Disjoint (E i) (E j))
    (hr : ∀ x, 0 ≤ r x) {b : ℝ} (hs : ∀ j, ∑ y, (if j ∈ E y then r y else 0) ≤ b)
    (x : T) : ∑ y ∈ N x, r y ≤ b * (E x).card := by
  let g := fun y => ∑ j ∈ E x, if j ∈ E y then r y else 0
  have hg (i : V) (y : T) : 0 ≤ (if i ∈ E y then r y else 0) := by
    split
    · exact hr y
    · exact le_rfl
  calc
    _ ≤ ∑ y ∈ N x, g y := by
      refine sum_le_sum fun y hy => ?_
      obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp (hn x y hy)
      simpa [g,hj] using single_le_sum (f := fun i => if i ∈ E y then r y else 0)
        (fun j _ => hg j y) hi
    _ ≤ ∑ y, g y := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun _ _ _ => sum_nonneg fun i _ => hg i _
    _ ≤ _ := by
      unfold g
      rw [sum_comm]
      simpa [mul_comm b] using sum_le_sum (s := E x) (fun i _ => hs i)

omit [DecidableEq T] in
theorem penalty_am (hr : ∀ i, 0 ≤ r i) (hN : ∀ i j, j ∈ N i ↔ i ∈ N j) (f : T → ℝ) :
    penalty N (fun i => |f i| * r i) univ ≤ ∑ i, (f i)^2 * r i * ∑ j ∈ N i, r j := by
  let b := fun i j => if j ∈ N i then r i * r j else 0
  have he (i j : T) : b j i = b i j := by simp [b,hN j i,mul_comm]
  have hh (i j : T) : 0 ≤ b i j := by
    unfold b
    split
    · exact mul_nonneg (hr _) (hr _)
    · exact le_rfl
  have hs (i j : T) : |f i| * (|f j| * b i j) ≤
      (f i)^2/2 * b i j + (f j)^2/2 * b j i := by
    rw [he j i,← add_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hh _ _)
    nlinarith only [sq_abs (f i),sq_abs (f j),sq_nonneg (|f i|-|f j|)]
  calc
    _ = ∑ i, ∑ j, |f i| * (|f j| * b i j) := by
      unfold penalty
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      simp only [b,mul_ite,mul_zero,sum_ite_mem,univ_inter]
      exact sum_congr rfl fun j _ => by ring
    _ ≤ _ := by
      refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hs i j) ?_
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun i j => (f j)^2/2 * b j i),← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum,← add_mul,add_halves]
      simp only [b,sum_ite_mem,univ_inter,← Finset.mul_sum,le_refl,mul_assoc]

end Growth

end Kondo
