module

public import Kondo.SpinPair

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

def diagonalState (x : Config V) : Op V →ₗ[ℝ] ℝ where
  toFun A := A x x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem diagonal_state (x : Config V) : State (diagonalState x) := by
  refine ⟨Matrix.one_apply_eq x,fun _ => rfl,fun A => ?_⟩
  change 0 ≤ (Aᵀ * A) x x
  rw [Matrix.mul_apply]
  exact sum_nonneg fun i _ => mul_self_nonneg _

theorem at_diag (x : Config V) (i : V) (A : Atom) :
    diagonalState x (atSite i A) = A (x i) (x i) := by
  change atSite i A x x = _
  simp [atSite]

theorem at_diag_pair (x : Config V) {i j : V} (h : i ≠ j) (A B : Atom) :
    diagonalState x (atSite i A * atSite j B) = A (x i) (x i) * B (x j) (x j) := by
  change (atSite i A * atSite j B) x x = _
  rw [Matrix.mul_apply,sum_eq_single x]
  · simp [atSite]
  · intro y _ hy
    simp only [atSite,of_apply]
    split_ifs with h1 h2
    · have he : y i = x i := by simpa [h] using congrFun h2 i
      rw [he,Function.update_eq_self] at h1
      exact (hy h1.symm).elim
    all_goals simp
  simp

def poles (η : V → ℝ) : Config V := fun i => if η i = 1 then 4 else 5

omit [Fintype V] in
theorem z_poles (hp : ∀ i, η i * η i = 1) (i : V) :
    locZ (poles η i) (poles η i) = η i/2 ∧ raiseS (poles η i) (poles η i) = 0 := by
  have he : η i = 1 ∨ η i = -1 := by
    have h0 : (η i - 1) * (η i + 1) = 0 := by linarith [hp i]
    simpa [sub_eq_zero,eq_neg_iff_add_eq_zero] using mul_eq_zero.mp h0
  rcases he with h|h <;> norm_num [poles,h,z_diag,raiseS,E,Matrix.single_apply]

theorem spinPair_self (i : V) : spinPair i i = (3/4:ℝ) • 1 := by
  rw [spinPair,Nat.cast_ofNat,← lift_mul,← lift_mul,← lift_mul,← lift_add,car_spin,z_square,lift_smul,
    lift_one]
  module

theorem polar_test (hp : ∀ i, η i * η i = 1) {i j : V} (hne : i ≠ j) :
    diagonalState (poles η) (spinPair i j) = η i * η j / 4 := by
  rw [spinPair,Nat.cast_ofNat,map_add,map_smul,map_add,smul_eq_mul,at_diag_pair _ hne,at_diag_pair _ hne,
    at_diag_pair _ hne,transpose_apply,transpose_apply,(z_poles hp i).1,(z_poles hp j).1,
    (z_poles hp i).2,(z_poles hp j).2]
  ring

end Kondo
