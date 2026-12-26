module

public import Kondo.ConeWalk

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

abbrev Route (V : Type) (n : ℕ) := Fin n → V × V

def extend (x : V × V) (r : Route V n) : Route V (n+1) := Fin.cons x r

theorem route_sum {B : Type} [AddCommMonoid B] (G : Route V (n+1) → B) :
    ∑ r, G r = ∑ r : Route V n, ∑ x : V × V, G (extend x r) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => V × V)) G,
    Fintype.sum_prod_type,sum_comm]
  rfl

def footprint (i : V) : {n : ℕ} → Route V n → Finset V :=
  @Nat.rec (fun n => Route V n → Finset V) (fun _ => {i})
    (fun _ recu r => insert (r 0).1 (insert (r 0).2 (recu (Fin.tail r))))

omit [Fintype V] in
@[simp] theorem footprint_start (i : V) (r : Route V 0) : footprint i r = {i} := rfl

omit [Fintype V] in
@[simp] theorem footprint_step (i : V) (x : V × V) (r : Route V n) :
    footprint i (extend x r) = insert x.1 (insert x.2 (footprint i r)) := by
  change insert ((extend x r) 0).1 (insert ((extend x r) 0).2
    (footprint i (Fin.tail (extend x r)))) = _
  simp [extend]

omit [Fintype V] in
theorem route_cases {P : Route V (n+1) → Prop} (r : Route V (n+1))
    (h : ∀ x p, P (extend x p)) : P r := by
  obtain ⟨⟨x,p⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => V × V)).surjective r
  exact h x p

omit [Fintype V] in
theorem foot_size (i : V) (r : Route V n) : (footprint i r).card ≤ 2*n+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction r using route_cases with
    | h x p =>
      rw [footprint_step]
      have ha := card_insert_le x.2 (footprint i p)
      have hb := card_insert_le x.1 (insert x.2 (footprint i p))
      have hc := ih p
      omega

omit [Fintype V] in
theorem foot_root (i : V) (r : Route V n) : i ∈ footprint i r := by
  induction n with
  | zero => simp
  | succ n ih =>
    induction r using route_cases with
    | h x p => simp [ih p]

end Growth

end Kondo
