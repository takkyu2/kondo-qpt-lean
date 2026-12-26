module

public import Kondo.Lift
public import Kondo.Atom

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

theorem local_parity (s : Bool) :
    diagonal parity * lower s = -(lower s * diagonal parity) := by
  rw [parityQ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    show charge * charge * lower s = lower s - lower s * (charge * charge) from
      eq_sub_of_add_eq (lower_flip s)]
  module

theorem local_parity_sq (b : Orb) : parity b * parity b = 1 := by
  unfold parity
  split <;> norm_num

variable {V : Type} [Fintype V] (o : V → ℕ)

@[simp] theorem jw_trans (i : V) : (jw o i)ᵀ = jw o i := by simp [jw]

@[simp] theorem jw_twice (i : V) : jw o i * jw o i = 1 := by
  unfold jw
  rw [diagonal_mul_diagonal]
  have h (x : Config V) :
      (∏ j, if o j < o i then parity (x j) else 1) *
        (∏ j, if o j < o i then parity (x j) else 1) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro j _
    split <;> simp [local_parity_sq]
  simp_rw [h]
  exact diagonal_one

theorem jw_commute (i j : V) : jw o i * jw o j = jw o j * jw o i := by
  simp only [jw, diagonal_mul_diagonal]
  congr 1
  ext
  exact mul_comm _ _

theorem jw_later {i j : V} (h : o i ≤ o j) (A : Atom) :
    jw o i * atSite j A = atSite j A * jw o i := by
  conv_rhs => rw [← one_smul ℝ (atSite j A * jw o i)]
  apply diagonal_move
  intro x b
  rw [one_mul, mul_comm]
  congr 1
  apply prod_congr rfl
  intro k _
  by_cases hkj : k = j
  · subst k
    simp [not_lt.mpr h]
  · rw [Function.update_of_ne hkj]

theorem jw_earlier {i j : V} (h : o j < o i) {A : Atom} (s : ℝ)
    (ha : diagonal parity * A = s • (A * diagonal parity)) :
    jw o i * atSite j A = s • (atSite j A * jw o i) := by
  apply diagonal_move
  intro x b
  have hh := congrArg (fun B : Atom => B (x j) b) ha
  simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at hh
  have he : (∏ k ∈ univ.erase j, if o k < o i then parity (Function.update x j b k) else 1)
      = ∏ k ∈ univ.erase j, if o k < o i then parity (x k) else 1 := by
    apply prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (mem_erase.mp hk).1]
  rw [← mul_prod_erase _ _ (mem_univ j),
      ← mul_prod_erase univ (fun k => if o k < o i then parity (Function.update x j b k) else 1)
        (mem_univ j), he]
  simp only [h, ↓reduceIte, Function.update_self]
  rw [mul_right_comm, hh]
  ring

theorem jw_here (i : V) (A : Atom) :
    jw o i * atSite i A = atSite i A * jw o i :=
  jw_later o le_rfl A

theorem jw_even (i j : V) {A : Atom}
    (h : diagonal parity * A = A * diagonal parity) :
    jw o i * atSite j A = atSite j A * jw o i := by
  rcases lt_or_ge (o j) (o i) with hij|hij
  · simpa using jw_earlier o hij (A := A) 1 (by simpa using h)
  · exact jw_later o hij A

theorem left_string (i : V) (A B : Atom) :
    (jw o i * atSite i A) * (jw o i * atSite i B) = atSite i (A * B) := by
  rw [← mul_assoc, mul_assoc _ (atSite i A), ← jw_here, ← mul_assoc, jw_twice,
    one_mul, lift_mul]

theorem c_trans (i : V) (s : Bool) :
    (c o i s)ᵀ = jw o i * atSite i (lower s)ᵀ := by
  rw [c, transpose_mul, lift_transpose, jw_trans, jw_here]

theorem pair_here (i : V) (s t : Bool) :
    (c o i s)ᵀ * c o i t = atSite i ((lower s)ᵀ * lower t) := by
  rw [c_trans, c, left_string]

theorem odd_earlier {i j : V} (h : o i < o j) (A B : Atom)
    (ha : diagonal parity * A = -(A * diagonal parity)) :
    (jw o i * atSite i A) * (jw o j * atSite j B) =
      -((jw o j * atSite j B) * (jw o i * atSite i A)) := by
  have hij : i ≠ j := ne_of_apply_ne o h.ne
  have hs : atSite i A * jw o j = -(jw o j * atSite i A) := by
    rw [jw_earlier o h (-1) (by simpa using ha), neg_one_smul, neg_neg]
  rw [mul_assoc, ← mul_assoc (atSite i A), hs, neg_mul, mul_neg,
    mul_assoc (jw o j), disjoint_sites hij, ← mul_assoc, jw_commute,
    mul_assoc, ← mul_assoc (jw o i) (atSite j B), jw_later o h.le]
  simp only [mul_assoc]

theorem odd_different (ho : Function.Injective o) {i j : V} (h : i ≠ j)
    (A B : Atom) (ha : diagonal parity * A = -(A * diagonal parity))
    (hb : diagonal parity * B = -(B * diagonal parity)) :
    (jw o i * atSite i A) * (jw o j * atSite j B) =
      -((jw o j * atSite j B) * (jw o i * atSite i A)) := by
  rcases lt_or_gt_of_ne (ho.ne h) with h'|h'
  · exact odd_earlier o h' A B ha
  · rw [odd_earlier o h' B A hb, neg_neg]

theorem car (ho : Function.Injective o) (i j : V) (s t : Bool) :
    c o i s * c o j t + c o j t * c o i s = 0 := by
  by_cases h : i = j
  · subst j
    rw [c, c, left_string, left_string, ← lift_add, local_car, lift_zero]
  · rw [c, c, odd_different o ho h _ _ (local_parity s) (local_parity t), neg_add_cancel]

theorem car_mixed (ho : Function.Injective o) (i j : V) (s t : Bool) :
    c o i s * (c o j t)ᵀ + (c o j t)ᵀ * c o i s =
      if i = j ∧ s = t then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [c_trans, c, left_string, left_string, ← lift_add, local_mixed]
    split <;> simp_all
  · have hb : diagonal parity * (lower t)ᵀ = -((lower t)ᵀ * diagonal parity) := by
      have ht := congrArg Matrix.transpose (local_parity t)
      simp only [transpose_mul, transpose_neg, diagonal_transpose] at ht
      rw [ht, neg_neg]
    rw [c_trans, c, odd_different o ho h _ _ (local_parity s) hb]
    simp [h]

end Kondo
