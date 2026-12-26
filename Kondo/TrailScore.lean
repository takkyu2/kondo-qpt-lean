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

def localFee (J : V → V → ℝ) (S : Finset V) (x : V × V) :=
  if Disjoint S (ends x) then 0 else load J x

def score (J : V → V → ℝ) (i : V) : {n : ℕ} → Route V n → ℝ :=
  @Nat.rec (fun n => Route V n → ℝ) (fun _ => 1)
    (fun _ recu r => 2 * localFee J (footprint i (Fin.tail r)) (r 0) * recu (Fin.tail r))

omit [Fintype V] in
@[simp] theorem score_start (J : V → V → ℝ) (i : V) (r : Route V 0) : score J i r = 1 := rfl

omit [Fintype V] in
@[simp] theorem score_step (J : V → V → ℝ) (i : V) (x : V × V) (r : Route V n) :
    score J i (extend x r) = 2 * localFee J (footprint i r) x * score J i r := by
  change 2 * localFee J (footprint i (Fin.tail (extend x r))) (extend x r 0) *
    score J i (Fin.tail (extend x r)) = _
  simp [extend]

omit [Fintype V] in
theorem score_nn (J : V → V → ℝ) (i : V) (r : Route V n) : 0 ≤ score J i r := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [score_step]
      refine mul_nonneg (mul_nonneg (by norm_num) ?_) (ih p)
      unfold localFee
      split
      · exact le_rfl
      · exact load_nn _ _

omit [Fintype V] in
theorem score_live {x : V × V} {r : Route V n} (h : score J i (extend x r) ≠ 0) :
    score J i r ≠ 0 ∧ load J x ≠ 0 ∧ (x.1 ∈ footprint i r ∨ x.2 ∈ footprint i r) := by
  rw [score_step,localFee] at h
  split at h
  · simp at h
  · rename_i hn
    obtain ⟨y,hy,hx⟩ := not_disjoint_iff.mp hn
    obtain ⟨hu,hp⟩ := mul_ne_zero_iff.mp h
    refine ⟨hp,(mul_ne_zero_iff.mp hu).2,?_⟩
    simp only [ends,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact .inl hy
    · exact .inr hy

omit [Fintype V] in
theorem score_size {r : Route V n} (h : score J i r ≠ 0) :
    (footprint i r).card ≤ n+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      obtain ⟨hp,_,he⟩ := score_live h
      have ht := ih hp
      rw [footprint_step]
      rcases he with hx|hx
      · rw [insert_eq_of_mem (mem_insert_of_mem hx)]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right ht _)
      · rw [insert_eq_of_mem hx]
        exact (card_insert_le _ _).trans (Nat.add_le_add_right ht _)

theorem score_cap (ho : Function.Injective o) (hj : ∀ i, J i i = 0)
    (hg : 0 ≤ g) (hu : 0 ≤ u) (hb : 3*g/4+u/2 ≤ 1) (l : Label V) (r : Route V n) :
    Cap (body o J g u l r) (score J l.1 r) := by
  induction n with
  | zero => exact (leg_cap ho l).2
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [body_step,score_step,localFee]
      split
      · rename_i he
        have hh := comm_zero x (fun j hj => body_away ho J g u l p
          (disjoint_right.mp he hj)) J g u
        rw [hh,mul_zero,zero_mul]
        exact Cap.zero
      exact (term_cap ho hj hg hu hb x).commutator (ih p)

end Growth

end Kondo
