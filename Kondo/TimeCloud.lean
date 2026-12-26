module

public import Kondo.TimeTree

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

def zone (x : Branch T D) := F.area x.1 x.2.1 ∪ F.area x.1 x.2.2

def far (S R : Finset (Branch T D)) :=
  ∀ x ∈ S, ∀ y ∈ R, Disjoint (F.zone x) (F.zone y)

def charge (w : T → ℝ) (x : Branch T D) :=
  |w x.1| * F.bound x.1 x.2.1 * F.bound x.1 x.2.2

omit [DecidableEq T] [DecidableEq D] [Fintype D] in
theorem nn (i : T) (d : D) : 0 ≤ F.bound i d :=
  (F.cap i d _ (Set.left_mem_Icc.mpr zero_le_one)).1

omit [DecidableEq T] [DecidableEq D] [Fintype D] in
theorem root (x : Branch T D) : F.home x.1 ∈ F.zone x := mem_union_left _ (F.base _ _)

omit [DecidableEq T] [DecidableEq D] [Fintype D] in
theorem charge_nn (w : T → ℝ) (x : Branch T D) : 0 ≤ F.charge w x :=
  mul_nonneg (mul_nonneg (abs_nonneg _) (F.nn _ _)) (F.nn _ _)

omit [DecidableEq D] [Fintype D] in
theorem chosen_cap (hs : distinct S) (p : D × D → D) :
    Cap (ordered o (chosen F.path p S) (roots S) 0)
      (∏ x ∈ S, F.bound x.1 (p x.2)) := by
  let b := fun i => ∑ x ∈ S, if x.1 = i then F.bound x.1 (p x.2) else 0
  have he (x : Branch T D) (hx : x ∈ S) : b x.1 = F.bound x.1 (p x.2) := by
    unfold b
    rw [sum_eq_single_of_mem x hx]
    · simp
    exact fun y hy hn => ite_eq_right (fun h => hn (hs hy hx h))
  have hb (i : T) (s : ℝ) (ht : s ∈ Set.Icc (0:ℝ) 1) :
      Cap (chosen F.path p S i s) (b i) := by
    refine Cap.sum S (fun x _ => ?_)
    split
    · rename_i h
      subst i
      exact F.cap _ _ _ ht
    · exact Cap.zero
  have h := ordered_cost o (chosen_cont F.cont p S) hb (roots S)
  rw [roots,prod_image hs,prod_congr rfl he] at h
  exact h

omit [DecidableEq D] [Fintype D] in
theorem tree_bound (o : T → ℕ) (w : T → ℝ) (S : Finset (Branch T D)) :
    Cap (branchTerm o F.path w S) (∏ x ∈ S, F.charge w x) := by
  rw [branchTerm]
  split
  · rename_i hs
    have h := (((F.chosen_cap (o := o) hs Prod.fst).tr).mul
      (F.chosen_cap (o := o) hs Prod.snd)).scale (∏ i ∈ roots S, w i)
    rw [roots,prod_image hs,Finset.abs_prod,← mul_assoc,← prod_mul_distrib,← prod_mul_distrib] at h
    rw [roots,prod_image hs]
    exact h
  · exact Cap.zero.mono (prod_nonneg fun _ _ => F.charge_nn _ _)

variable [Fintype T]

def mask (x : Branch T D) := univ.filter (fun y => ¬ Disjoint (F.zone x) (F.zone y))

omit [DecidableEq T] [DecidableEq D] in
@[simp] theorem mem_mask {x y : Branch T D} :
    y ∈ F.mask x ↔ ¬ Disjoint (F.zone x) (F.zone y) := by simp [mask]

omit [DecidableEq T] [DecidableEq D] in
theorem mask_far (h : ∀ x ∈ S, Disjoint (F.mask x) R) : F.far S R := by
  intro x hx y hy
  by_contra hn
  exact disjoint_left.mp (h x hx) ((F.mem_mask).mpr hn) hy

end Cloud

end Polymer

end Kondo
