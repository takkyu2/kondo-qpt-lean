module

public import Kondo.Majorana

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] (o : V → ℕ) (J : V → V → ℝ)

def rowSq (i : V) : ℝ := ∑ j : V, J i j ^ 2

def bath (i : V) (m : Leg) : Op V := ∑ j : V, J i j • maj o j m

def legHop (i : V) (m : Leg) : Op V :=
  phase m • (maj o i m * bath o J i (opposite m))

def starHop (i : V) : Op V := (1/2 : ℝ) • ∑ m : Leg, legHop o J i m

theorem bath_trans (i : V) (m : Leg) :
    (bath o J i m)ᵀ = (-phase m) • bath o J i m := by
  rw [bath, transpose_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  rw [transpose_smul, maj_sign, smul_comm]

theorem bath_norm (ho : Function.Injective o) (i : V) (m : Leg) :
    (bath o J i m)ᵀ * bath o J i m = rowSq J i • (1 : Op V) := by
  let a (j : V) := J i j • maj o j m
  have single (j : V) :
      (a j)ᵀ * a j = J i j^2 • (1 : Op V) := by
    unfold a
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm, maj_norm, smul_smul, sq]
  have pair (j k : V) (h : j ≠ k) : (a j)ᵀ * a k = -((a k)ᵀ * a j) := by
    unfold a
    rw [transpose_smul, transpose_smul, maj_sign, maj_sign, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, maj_swap o ho h]
    simp only [smul_neg, smul_smul]
    congr 2
    ring
  have sqsum (s : Finset V) :
      (∑ j ∈ s, a j)ᵀ * ∑ j ∈ s, a j = (∑ j ∈ s, J i j ^ 2) • (1 : Op V) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      have cross : (a j)ᵀ * (∑ k ∈ s, a k) = -((∑ k ∈ s, a k)ᵀ * a j) := by
        rw [transpose_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply sum_congr rfl
        intro k hk
        exact pair j k (ne_of_mem_of_not_mem hk hj).symm
      rw [sum_insert hj, sum_insert hj, transpose_add, add_mul, mul_add, mul_add, cross,
        ih, single, add_smul]
      abel
  exact sqsum univ

theorem bath_even {i : V} (h : J i i = 0) {A : Atom} (ha : EvenLocal A) (m : Leg) :
    atSite i A * bath o J i m = bath o J i m * atSite i A := by
  rw [bath, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases hij : i = j
  · subst j; simp [h]
  · rw [smul_mul_assoc, mul_smul_comm, maj_even o hij ha]

theorem bath_swap (ho : Function.Injective o) {i : V} (h : J i i = 0) (m n : Leg) :
    bath o J i m * maj o i n = -(maj o i n * bath o J i m) := by
  rw [bath, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases hij : j = i
  · subst j; simp [h]
  · rw [smul_mul_assoc, mul_smul_comm, maj_swap o ho hij, smul_neg]

theorem phase_sq (m : Leg) : phase m * phase m = 1 := by
  unfold phase
  split <;> norm_num

theorem phase_opp (m : Leg) : phase (opposite m) = -phase m := by
  obtain ⟨s, r⟩ := m
  cases r <;> simp [phase, opposite]

theorem leg_symmetric (ho : Function.Injective o) {i : V} (h : J i i = 0) (m : Leg) :
    (legHop o J i m)ᵀ = legHop o J i m := by
  rw [legHop, transpose_smul, transpose_mul, bath_trans, phase_opp, maj_sign, neg_neg,
    smul_mul_assoc, mul_smul_comm, bath_swap o J ho h, smul_neg, neg_smul, neg_neg,
    smul_smul, phase_sq, one_smul]

theorem leg_norm (ho : Function.Injective o) (i : V) (m : Leg) :
    (legHop o J i m)ᵀ * legHop o J i m = rowSq J i • (1 : Op V) := by
  rw [legHop, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
    phase_sq, one_smul, mul_assoc, ← mul_assoc (maj o i m)ᵀ, maj_norm,
    one_mul, bath_norm o J ho]

theorem leg_gram (ho : Function.Injective o) {i : V} (h : J i i = 0) (m n : Leg) :
    P i * ((legHop o J i m)ᵀ * legHop o J i n) * P i =
      if m = n then rowSq J i • P i else 0 := by
  split
  · subst n
    rw [leg_norm o J ho, mul_smul_comm, mul_one, smul_mul_assoc, P_sq]
  · rename_i hmn
    have hp (k : Leg) : P i * bath o J i k = bath o J i k * P i := bath_even o J h evenP k
    have ht (k : Leg) : P i * (bath o J i k)ᵀ = (bath o J i k)ᵀ * P i := by
      rw [bath_trans, mul_smul_comm, smul_mul_assoc, hp]
    rw [legHop, legHop, transpose_smul, transpose_mul, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
    simp only [← mul_assoc, ht]
    rw [mul_assoc _ (bath o J i (opposite n)), ← hp]
    simp only [mul_assoc]
    have hg : P i * ((maj o i m)ᵀ * (maj o i n * P i)) = 0 := by
      simpa [mul_assoc, hmn] using maj_gram o i m n
    rw [← mul_assoc (maj o i n), ← mul_assoc (maj o i m)ᵀ, ← mul_assoc (P i), hg,
      zero_mul, mul_zero, smul_zero, smul_zero]

theorem leg_flip {i : V} (h : J i i = 0) (m : Leg) :
    Q i * legHop o J i m + legHop o J i m * Q i = legHop o J i m := by
  have hq (k : Leg) : Q i * bath o J i k = bath o J i k * Q i := bath_even o J h evenQ k
  rw [legHop, mul_smul_comm, smul_mul_assoc, ← smul_add, ← mul_assoc, mul_assoc (maj o i m),
    ← hq, ← mul_assoc, ← add_mul, maj_flip]

end Kondo
