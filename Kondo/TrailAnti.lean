module

public import Kondo.TrailBody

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

theorem apart_trans {i : V} (h : apart o i X) : apart o i Xᵀ := by
  intro p B hb
  have hh := congrArg Matrix.transpose (h p _ hb.transpose)
  simp only [transpose_mul,transpose_smul,← place_trans,transpose_transpose] at hh
  rw [hh,smul_smul,sign_square,one_smul]

theorem anti_body (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (l : Label V)
    (r : Route V n) (h : ∀ i ∈ footprint l.1 r, apart o i X) :
    anti X (body o J g u l r) = 0 := by
  induction n with
  | zero => exact (h _ (foot_root _ _)).leg l.2.1 l.2.2
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [body_step]
      apply zero_pair_step
      · exact ih p (fun i hi => h i (by simp [hi]))
      have hz := comm_zero x (fun j hj => h j (by simp [ends] at hj; simp; tauto)) J g u
      rw [hz]
      simp [anti]

theorem body_sep (ho : Function.Injective o) (J : V → V → ℝ) (g u : ℝ)
    (l m : Label V) {k : ℕ} (r : Route V n) (p : Route V k)
    (h : Disjoint (footprint l.1 r) (footprint m.1 p)) :
    let A := body o J g u l r
    let B := body o J g u m p
    A * B = -(B * A) ∧ A * Bᵀ = -(Bᵀ * A) := by
  have h1 := anti_body o J g u m p (fun j hj =>
    body_away ho J g u l r (disjoint_right.mp h hj))
  have h2 := anti_body o J g u l r (fun j hj =>
    apart_trans (body_away ho J g u m p (disjoint_left.mp h hj)))
  exact ⟨eq_neg_of_add_eq_zero_left h1,eq_neg_of_add_eq_zero_right h2⟩

end Growth

end Kondo
