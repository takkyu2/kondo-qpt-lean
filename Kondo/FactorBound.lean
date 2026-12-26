module

public import Kondo.JGram
public import Kondo.SplitNorm

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {s : ℝ}

open Resp

namespace Levels

variable (L : Levels A) (w : Weights (Config V)) {a b : ℝ}

theorem bound_orth {X : V → Op V} (ha : 0 ≤ a)
    (h1 : ∀ i, L.avg w (anti (X i)ᵀ (X i)) ≤ a^2)
    (h2 : ∀ i j, i ≠ j → anti (X i)ᵀ (X j) = 0) : Bound (L.cols w X) a := by
  refine bound_diag ha h1 ?_
  ext i j
  rw [gram]
  by_cases he : i = j
  · subst j
    rw [diagonal_apply_eq]
  rw [diagonal_apply_ne _ he,h2 i j he,map_zero,Complex.ofReal_zero]

theorem bound_odd (ho : Function.Injective o) {F : Atom} (hf : Graded true F)
    (ha : 0 ≤ a) (h : ∀ i, L.avg w (atSite i (anti Fᵀ F)) ≤ a^2) :
    Bound (L.cols w (oddLine o F)) a := by
  refine L.bound_orth w ha (fun i => ?_) fun _ _ hi => odd_anti ho hf hi
  rw [odd_pair]
  exact h i

def away (o : V → ℕ) (j : V) (B F : Atom) (i : V) :=
  if i = j then 0 else atSite j B * oddLine o F i

theorem bound_away (ho : Function.Injective o) {F B : Atom} (hf : Graded true F)
    (hb : EvenLocal B) (hn : B * Bᵀ = Bᵀ * B) (j : V) (ha : 0 ≤ a)
    (h : ∀ i, L.avg w (atSite j (Bᵀ * B) * atSite i (anti Fᵀ F)) ≤ a^2) :
    Bound (L.cols w (away o j B F)) a := by
  apply L.bound_orth w ha
  · intro i
    by_cases hi : i = j
    · simp [away,hi,anti,sq_nonneg]
    rw [away,ite_eq_right hi,with_factor o hb hn F j hi hi,odd_pair]
    exact h i
  intro i k hne
  by_cases hi : i=j
  · simp [away,hi,anti]
  by_cases hk : k=j
  · simp [away,hk,anti]
  rw [away,away,ite_eq_right hi,ite_eq_right hk,with_factor o hb hn F j hi hk,
    odd_anti ho hf hne,mul_zero]

theorem bound_focus (o : V → ℕ) (F : Atom) (j : V) (ha : 0 ≤ a)
    (h : L.avg w (atSite j (anti Fᵀ F)) ≤ a^2) :
    Bound (L.cols w (fun i => if i = j then oddLine o F i else 0)) a := by
  apply L.bound_orth w ha
  · intro i
    by_cases hi : i = j
    · subst i
      rw [ite_eq_left rfl,odd_pair]
      exact h
    simp [hi,anti,sq_nonneg]
  intro i k hne
  by_cases hi : i = j
  · subst i
    simp [Ne.symm hne,anti]
  simp [hi,anti]

end Levels

end Kondo
