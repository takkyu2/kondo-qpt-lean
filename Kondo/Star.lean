module

public import Kondo.Bath

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ)

theorem star_trans (ho : Function.Injective o) {i : V} (h : J i i = 0) :
    (starHop o J i)ᵀ = starHop o J i := by
  simp only [starHop, transpose_smul, transpose_sum, leg_symmetric o J ho h]

theorem star_flip {i : V} (h : J i i = 0) :
    Q i * starHop o J i + starHop o J i * Q i = starHop o J i := by
  simp only [starHop, mul_smul_comm, smul_mul_assoc, ← smul_add, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib, leg_flip o J h]

theorem star_Pnorm (ho : Function.Injective o) {i : V} (h : J i i = 0) :
    (starHop o J i * P i)ᵀ * (starHop o J i * P i) = rowSq J i • P i := by
  rw [transpose_mul, P_trans, mul_assoc, ← mul_assoc (starHop o J i)ᵀ, ← mul_assoc (P i)]
  simp only [starHop, transpose_smul, transpose_sum, smul_mul_assoc, mul_smul_comm,
    Finset.sum_mul, Finset.mul_sum, leg_gram o J ho h]
  simp [Leg, Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℝ]
  module

theorem leg_pair {i j : V} (h : i ≠ j) (ho : Function.Injective o) (s : Bool) :
    (1/2 : ℝ) • (phase (s,false) • (maj o i (s,false) * maj o j (opposite (s,false))) +
      phase (s,true) • (maj o i (s,true) * maj o j (opposite (s,true)))) =
      (c o i s)ᵀ * c o j s + (c o j s)ᵀ * c o i s := by
  have hc : c o i s * (c o j s)ᵀ = -((c o j s)ᵀ * c o i s) :=
    eq_neg_of_add_eq_zero_left (by simpa [h] using car_mixed o ho i j s s)
  simp [phase, opposite, maj_eq, mul_add, add_mul, mul_sub, sub_mul, hc]
  module

theorem star_eq (ho : Function.Injective o) {i : V} (h : J i i = 0) :
    starHop o J i =
      ∑ j : V, ∑ s : Bool, J i j • ((c o i s)ᵀ * c o j s + (c o j s)ᵀ * c o i s) := by
  simp only [starHop, legHop, bath, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j; simp [h]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [← leg_pair o hij ho s, Fintype.sum_bool, add_comm]
  simp only [smul_add, smul_smul, mul_left_comm, mul_comm]

theorem kinetic_eq (ho : Function.Injective o)
    (h : ∀ i, J i i = 0) (hs : ∀ i j, J i j = J j i) :
    kinetic o J = (-1/2 : ℝ) • ∑ i : V, starHop o J i := by
  have hflip :
      (∑ i : V, ∑ j : V, ∑ s : Bool, J i j • ((c o j s)ᵀ * c o i s)) =
        ∑ i : V, ∑ j : V, ∑ s : Bool, J i j • ((c o i s)ᵀ * c o j s) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs j i]
  simp only [kinetic, star_eq o J ho (h _), smul_add, Finset.sum_add_distrib]
  rw [hflip]
  module

variable {ω : Op V →ₗ[ℝ] ℝ}

/-- A quadratic estimate for a sum in the state seminorm. -/
theorem State.sum_sq {ι : Type} [Fintype ι] (h : State ω) (A : ι → Op V) :
    ω ((∑ m, A m)ᵀ * ∑ m, A m) ≤ (Fintype.card ι : ℝ) * ∑ m, ω ((A m)ᵀ * A m) := by
  have c (m n : ι) : ω ((A m)ᵀ * A n) + ω ((A n)ᵀ * A m) ≤
      ω ((A m)ᵀ * A m) + ω ((A n)ᵀ * A n) := by
    have hx := h.2.2 (A m - A n)
    simp only [transpose_sub, sub_mul, mul_sub, map_sub] at hx
    linarith
  have ht : (∑ m, ∑ n, ω ((A n)ᵀ * A m)) = ∑ m, ∑ n, ω ((A m)ᵀ * A n) :=
    Finset.sum_comm
  have hx := sum_le_sum (s := univ) fun m _ => sum_le_sum (s := univ) fun n _ => c m n
  simp only [Finset.sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, ← Finset.mul_sum, ht] at hx
  rw [transpose_sum, Finset.sum_mul, map_sum]
  simp_rw [show ∀ m, (A m)ᵀ * ∑ n, A n = ∑ n, (A m)ᵀ * A n from fun m => Finset.mul_sum _ _ _, map_sum]
  linarith

theorem star_bound (ho : Function.Injective o) (i : V) (hω : State ω) (A : Op V) :
    ω ((starHop o J i * A)ᵀ * (starHop o J i * A)) ≤
      4 * rowSq J i * ω (Aᵀ * A) := by
  have hx := hω.sum_sq (fun m => legHop o J i m * A)
  have ht (m : Leg) : (legHop o J i m * A)ᵀ * (legHop o J i m * A) =
      rowSq J i • (Aᵀ * A) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc (legHop o J i m)ᵀ, leg_norm o J ho,
      smul_mul_assoc, one_mul, mul_smul_comm]
  simp only [ht, sum_const, card_univ, Leg, Fintype.card_prod, Fintype.card_bool, map_smul,
    smul_eq_mul, nsmul_eq_mul] at hx
  norm_num at hx
  rw [starHop, smul_mul_assoc, Finset.sum_mul, transpose_smul, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith

theorem star_split (ho : Function.Injective o) {i : V} (h : J i i = 0) (hω : State ω) :
    ω (starHop o J i) =
      2 * (ω ((starHop o J i * P i)ᵀ * Q i) + ω ((starHop o J i * T i)ᵀ * Q i)) := by
  have hflip := star_flip o J h
  have hh : Q i * (starHop o J i * Q i) = 0 := by
    have hx := congrArg (fun B : Op V => B * Q i) hflip
    simp only [add_mul, mul_assoc, Q_sq] at hx
    exact add_eq_right.mp hx
  have ht : ω (Q i * starHop o J i) = ω (starHop o J i * Q i) := by
    simpa only [transpose_mul, Q_trans, star_trans o J ho h] using hω.2.1 (starHop o J i * Q i)
  have hx := congrArg ω hflip
  rw [map_add, ht] at hx
  rw [transpose_mul, transpose_mul, P_trans, T_trans, star_trans o J ho h,
    ← map_add, ← add_mul, ← add_mul, show P i + T i = 1 - Q i by unfold T; abel,
    sub_mul, one_mul, sub_mul, mul_assoc (Q i), hh, sub_zero]
  linarith

end Kondo
