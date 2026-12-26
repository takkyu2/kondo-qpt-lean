module

public import Kondo.Sign

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I J : Pattern V} {A B : Op V} {C : Table V}

theorem block_ext (h : ∀ I, A * block I = B * block I) : A = B := by
  have he := sum_congr (s₁ := univ) rfl fun I _ => h I
  rwa [← Finset.mul_sum, ← Finset.mul_sum, block_sum, mul_one, mul_one] at he

theorem sign_overlay (hd : Disjoint (active I) (active J)) :
    signPat (overlay I J) = signPat I * signPat J := by
  unfold signPat
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rcases disj_iff.mp hd i with hi | hi
  · simp [overlay,hi]
  · by_cases hj : I i = 0 <;> simp [overlay,hi,hj]

theorem Pure.comm_gamma (ha : Pure o I A) (hs : signPat I = 1) :
    Commute (gamma V) A := by
  apply block_ext
  intro J
  rw [mul_assoc, mul_assoc A, gamma_block, mul_smul_comm]
  by_cases hd : Disjoint (active I) (active J)
  · have he := ha.on_block (block_sq J)
    conv_lhs => rhs; rw [← he]
    rw [← mul_assoc, gamma_block, sign_overlay hd, hs, one_mul, smul_mul_assoc, he]
  rw [disj_iff] at hd
  push Not at hd
  obtain ⟨i,hi,hj⟩ := hd
  rw [ha.miss hi hj, mul_zero, smul_zero]

theorem Cluster.even_sum (h : Cluster o C) (s : Finset (Pattern V)) :
    Commute (gamma V) (∑ I ∈ s, C I) := by
  change _ * _ = _ * _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro I _
  by_cases hi : signPat I = 1
  · exact ((h.pure I).comm_gamma hi).eq
  · simp [h.even I hi]

theorem odd_vanish (h : Commute (gamma V) A) (hi : signPat I ≠ 1) :
    block I * A * block 0 = 0 := by
  have he : (signPat I - 1) • (block I * A * block 0) = 0 := by
    rw [sub_smul, one_smul, ← smul_mul_assoc, ← smul_mul_assoc,
      ← block_gamma, mul_assoc (block I) (gamma V) A, h.eq]
    simp [mul_assoc]
  exact (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hi)

theorem odd_piece (ho : Function.Injective o) (h : Commute (gamma V) A) (hi : signPat I ≠ 1) :
    piece o I A = 0 := by
  apply Pure.unique ho (piece_pure o ho _ _) (Pure.zero o _)
  rw [piece_column, odd_vanish h hi, zero_mul]

theorem create_even (ho : Function.Injective o) (h : Commute (gamma V) A) :
    Exterior o ∅ (create o A) := by
  rw [← sum_piece]
  intro i hi a
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro I _
  by_cases hk : signPat I = 1
  · exact (piece_pure o ho I A).exterior hk i hi a
  · rw [odd_piece ho h hk, mul_zero, zero_mul]

theorem dress_even (h : Cluster o C) (hx : Commute (gamma V) A) :
    Commute (gamma V) (dress (∑ I, C I) A) :=
  dress_algebra _ (h.even_sum _).symm hx

end Kondo
