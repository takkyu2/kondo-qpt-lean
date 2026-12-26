module

public import Kondo.TableComm
public import Kondo.WickOrderedAll

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gas

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {A B : Op V} {T : ℝ}

open Kondo.Wick

def neutral (A : Op V) :=
  ∀ i p, Commute (atSite i (pauli p)) A

theorem neutral.mul (h : neutral A) (k : neutral B) : neutral (A*B) :=
  fun i p => (h i p).mul_right (k i p)

theorem neutral_kinetic (o : V → ℕ) (J : V → V → ℝ) :
    neutral (kinetic o J) := by
  intro i p
  unfold kinetic
  apply Commute.neg_right
  apply Commute.sum_right
  intro j _
  apply Commute.sum_right
  intro k _
  apply Commute.sum_right
  intro t _
  exact ((pauli_commute_tr o i j t p).mul_right (pauli_commute o i k t p)).smul_right _

theorem neutral_timed (o : V → ℕ) (J : V → V → ℝ) (z : Wick.Leg V) :
    neutral (timed o J z) := by
  intro i p
  have h := neutral_kinetic o J i p
  have ht : Commute (atSite i (pauli p)) (orient z.1 (c o z.2.2.1 z.2.2.2)) := by
    unfold orient
    split
    · exact pauli_commute_tr _ _ _ _ _
    exact pauli_commute _ _ _ _ _
  exact (((h.smul_right z.2.1).exp_right).mul_right ht).mul_right
    (h.smul_right (-z.2.1)).exp_right

theorem neutral_prod (o : V → ℕ) (J : V → V → ℝ) (w : List (Wick.Leg V)) :
    neutral (Wick.product (timed o J) w) := by
  induction w with
  | nil => intro i p; simp [Wick.product]
  | cons z w ih =>
    rw [Wick.product,List.map_cons,List.prod_cons]
    exact (neutral_timed _ _ _).mul ih

end Gas

end Kondo
