module

public import Kondo.Geometry

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

omit [Fintype W]

def rank (e : D × V ≃ W) (i : W) :=
  ordering D (e.symm i).1 * Fintype.card V + ordering V (e.symm i).2

theorem rank_eq (e : D × V ≃ W) (a : D) (i : V) :
    rank e (e (a,i)) = ordering D a * Fintype.card V + ordering V i := by
  simp [rank]

theorem rank_lt {a b : D} (e : D × V ≃ W) (i j : V) (h : ordering D a < ordering D b) :
    rank e (e (a,i)) < rank e (e (b,j)) := by
  rw [rank_eq,rank_eq]
  have hi : ordering V i < Fintype.card V := (Fintype.equivFin V i).isLt
  have ht := Nat.mul_le_mul_right (Fintype.card V) (show ordering D a+1 ≤ ordering D b from h)
  rw [add_mul,one_mul] at ht
  omega

theorem rank_injective (e : D × V ≃ W) : Function.Injective (rank e) := by
  intro x y h
  obtain ⟨⟨a,i⟩,rfl⟩ := e.surjective x
  obtain ⟨⟨b,j⟩,rfl⟩ := e.surjective y
  rcases lt_trichotomy (ordering D a) (ordering D b) with ht|ht|ht
  · exact False.elim ((rank_lt e i j ht).ne h)
  · have he := ordering_injective D ht
    subst b
    rw [rank_eq,rank_eq,add_right_inj] at h
    exact congrArg _ (Prod.ext rfl (ordering_injective V h))
  exact False.elim ((rank_lt e j i ht).ne h.symm)

end Tiling

end Kondo
