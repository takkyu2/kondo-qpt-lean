module

public import Kondo.TrailTerm
public import Kondo.TrailWalk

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

def body (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (l : Label V) :
    {n : ℕ} → Route V n → Op V :=
  @Nat.rec (fun n => Route V n → Op V) (fun _ => leg o l)
    (fun _ recu r => comm (term o J g u (r 0)) (recu (Fin.tail r)))

@[simp] theorem body_start (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ) (l : Label V) (r : Route V 0) :
    body o J g u l r = leg o l := rfl

@[simp] theorem body_step (o : V → ℕ) (J : V → V → ℝ) (g u : ℝ)
    (l : Label V) (x : V × V) (r : Route V n) :
    body o J g u l (extend x r) = comm (term o J g u x) (body o J g u l r) := by
  change comm (term o J g u ((extend x r) 0)) (body o J g u l (Fin.tail (extend x r))) = _
  simp [extend]

theorem body_sum (o : V → ℕ) (hj : ∀ i j, J i j = J j i) (g u : ℝ)
    (l : Label V) (n : ℕ) :
    ∑ r : Route V n, body o J g u l r = Slab.nest (H o J g u) n (leg o l) := by
  induction n with
  | zero => rw [Fintype.sum_unique]; rfl
  | succ n ih =>
    rw [route_sum,Slab.nest_outer,← ih,comm_sumR]
    refine sum_congr rfl fun r _ => ?_
    simp only [body_step,← comm_sum,terms o hj]

theorem body_away (ho : Function.Injective o) (J : V → V → ℝ) (g u : ℝ)
    (l : Label V) (r : Route V n) (h : j ∉ footprint l.1 r) :
    apart o j (body o J g u l r) := by
  induction n with
  | zero =>
    rw [body_start]
    exact base_apart ho l _ (fun he => h (he ▸ mem_singleton_self l.1))
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [body_step]
      simp only [footprint_step,mem_insert,not_or] at h
      exact (ih p h.2.2).comm (term_inside ho _ _ _ _) (by simp [ends,h.1,h.2.1])

theorem body_same (o : V → ℕ) (g u : ℝ) (l : Label V) (r : Route V n)
    (h : ∀ i ∈ footprint l.1 r, ∀ j ∈ footprint l.1 r, J i j = K i j) :
    body o J g u l r = body o K g u l r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [body_step,body_step,term,term,h x.1 (by simp) x.2 (by simp)]
      exact congrArg _ (ih p (fun i hi j hj => h i (by simp [hi]) j (by simp [hj])))

end Growth

end Kondo
