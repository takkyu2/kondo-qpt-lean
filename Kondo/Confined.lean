module

public import Kondo.HopCap

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

variable {S R : Finset V} {X : Op V}

/-- This containment test applies to odd fields with their Jordan-Wigner strings. -/
def Confined (o : V → ℕ) (S : Finset V) (X : Op V) : Prop :=
  ∀ R, Disjoint S R → ∀ Y, Inside o R Y → Commute X Y

namespace Confined

theorem put {i : V} {Y : Atom} {p : Bool} (hy : Graded p Y) (hi : i ∈ S) :
    Confined o S (place o i p Y) := by
  intro R hr Z hz
  exact (hz i (disjoint_left.mp hr hi) p Y hy).symm

theorem field (o : V → ℕ) (i : V) (t : Bool) : Confined o {i} (c o i t) :=
  put (lower_odd t) (mem_singleton_self _)

theorem bond_term (o : V → ℕ) (i j : V) :
    Confined o {i,j} (bond o i j) := by
  intro R hr Z hz
  have hi : i ∉ R := disjoint_left.mp hr (mem_insert_self _ _)
  have hj : j ∉ R := disjoint_left.mp hr (by simp)
  have hc (k : V) (hk : k ∉ R) (t : Bool) : Commute (c o k t) Z :=
    (hz k hk true _ (lower_odd t)).symm
  have ht (k : V) (hk : k ∉ R) (t : Bool) : Commute (c o k t)ᵀ Z := by
    change Commute (place o k true (lower t))ᵀ Z
    rw [place_trans]
    exact (hz k hk true _ (lower_odd t).transpose).symm
  have h (x y : V) (hx : x ∉ R) (hy : y ∉ R) : Commute (link o x y) Z := by
    rw [link]
    apply Commute.neg_left
    change _ * Z = Z * _
    rw [Finset.sum_mul, Finset.mul_sum]
    exact sum_congr rfl fun t _ => ((ht x hx t).mul_left (hc y hy t)).eq
  exact (h i j hi hj).add_left (h j i hj hi)

theorem bracket (ha : Confined o R A) (hx : Confined o S X) :
    Confined o (S ∪ R) (comm A X) := by
  intro T ht Y hy
  obtain ⟨h1,h2⟩ := disjoint_union_left.mp ht
  have hc := ha _ h2 Y hy
  have hd := hx _ h1 Y hy
  exact (hc.mul_left hd).sub_left (hd.mul_left hc)

theorem vanish (hx : Confined o S X) (ha : Inside o R A) (h : Disjoint S R) :
    comm A X = 0 :=
  sub_eq_zero.mpr (hx _ h _ ha).symm.eq

end Confined

end Kondo
