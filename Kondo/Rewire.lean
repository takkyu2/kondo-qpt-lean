module

public import Kondo.Twist

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o r : V → ℕ} {θ : V → ℝ}

omit [Fintype V] in
theorem crossings (ho : Function.Injective o) (hr : Function.Injective r)
    (i j : V) (a : Orb) :
    crossing o r i j a true * crossing o r j i a true =
      (if o j < o i then parity a else 1) * (if r j < r i then parity a else 1) := by
  by_cases h : i = j
  · subst j; simp [crossing]
  rcases lt_or_gt_of_ne (ho.ne h) with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne (hr.ne h) with h₂ | h₂ <;>
    simp [crossing,h₁,h₂,not_lt.mpr h₁.le,not_lt.mpr h₂.le,local_parity_sq]

theorem wire_step (ho : Function.Injective o) (hr : Function.Injective r)
    (hθ : ∀ i, θ i * θ i = 1) (x : Config V) (i : V) (b : Orb) {p : Bool}
    (h : parity (x i) = signBit p * parity b) :
    diagonalSign o r θ x * diagonalSign o r θ (Function.update x i b) =
      if p then θ i * (lead o i x * lead r i x) else 1 := by
  have he : (∏ j, gate (x j) (θ j)) * (∏ j, gate (Function.update x i b j) (θ j)) =
      if p then θ i else 1 := by
    rw [← prod_mul_distrib,prod_eq_single i]
    · rw [Function.update_self,gate_step (hθ i) h]
    · intro j _ hj; rw [Function.update_of_ne hj,gate_sq _ (hθ j)]
    · simp
  rw [diagonalSign,diagonalSign,mul_mul_mul_comm,he,koszul_step o r x i b h]
  cases p
  · simp [crossing]
  simp only [↓reduceIte,lead,← prod_mul_distrib,crossings ho hr]

theorem graded_parity {p : Bool} {A : Atom} (h : Graded p A) {a b : Orb} (hn : A a b ≠ 0) :
    parity a = signBit p * parity b := by
  have ht := congrArg (fun B : Atom => B a b) h
  simp only [diagonal_mul,mul_diagonal,Matrix.smul_apply,smul_eq_mul] at ht
  apply mul_right_cancel₀ hn
  rw [ht]; ring

theorem place_entry (o : V → ℕ) (i : V) (p : Bool) (A : Atom) (x y : Config V) :
    place o i p A x y =
      if Function.update x i (y i) = y then
        (if p then lead o i x else 1) * A (x i) (y i) else 0 := by
  cases p <;> simp [place,jw,atSite,lead,mul_ite]

theorem wire_place (ho : Function.Injective o) (hr : Function.Injective r)
    (hθ : ∀ i, θ i * θ i = 1) (i : V) {p : Bool} {A : Atom} (h : Graded p A) :
    let F := diagonal (diagonalSign o r θ)
    F * place o i p A * F = (if p then θ i else 1) • place r i p A := by
  ext x y
  simp only [mul_diagonal,diagonal_mul,place_entry,Matrix.smul_apply,smul_eq_mul]
  split
  next he =>
    by_cases hz : A (x i) (y i) = 0
    · simp [hz]
    have ht := wire_step ho hr hθ x i (y i) (graded_parity h hz)
    rw [he] at ht
    rw [mul_right_comm,ht]
    cases p
    · simp
    simp only [↓reduceIte]
    linear_combination θ i * lead r i x * A (x i) (y i) * lead_sq o i x
  · simp

end Kondo
