module

public import Kondo.Inside

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I J : Pattern V} {A B D : Op V}

theorem Pure.leg (ha : Pure o I A) {i : V} (h : I i ≠ 0) : A * P i = A := by
  conv_lhs => rw [← ha.src]
  rw [mul_assoc, empty_piece ((active_mem _ _).mpr h), ha.src]

theorem Pure.no_return (ha : Pure o I A) {i : V} (h : I i ≠ 0) : P i * A = 0 := by
  conv_lhs => rw [← ha.dst i h]
  rw [← mul_assoc]
  have he : P i * partAt i (I i) = 0 := by
    rw [P, partAt, ← lift_mul]
    change atSite i (part 0 * part (I i)) = _
    simp [part_mul,Ne.symm h]
  rw [he, zero_mul]

theorem Pure.miss (ha : Pure o I A) {i : V} (h : I i ≠ 0) (hj : J i ≠ 0) :
    A * block J = 0 := by
  conv_lhs => rw [← ha.leg h]
  simp [mul_assoc,hj]

theorem Pure.overlap (ha : Pure o I A) (hb : Pure o J B) {i : V} (h : I i ≠ 0)
    (hj : J i ≠ 0) : A * B = 0 := by
  conv_lhs => rw [← ha.leg h]
  rw [mul_assoc, hb.no_return hj, mul_zero]

theorem Pure.gram_local (ha : Pure o I A) (hb : Pure o I B) (hd : Inside o (active I) D) :
    Inside o (active I) (Aᵀ * D * B) := by
  intro i hi p X hx
  have ht : I i = 0 := by simpa using hi
  have hh := congrArg Matrix.transpose (ha.away i ht p Xᵀ hx.transpose)
  simp only [transpose_mul, place_trans, transpose_transpose, transpose_smul] at hh
  rw [mul_assoc, hb.away i ht p X hx, mul_smul_comm, ← mul_assoc,
    mul_assoc Aᵀ D, hd i hi p X hx, ← mul_assoc Aᵀ, ← mul_assoc (place o i p X),
    ← mul_assoc (place o i p X), hh, smul_mul_assoc, smul_mul_assoc]

theorem Pure.gram (ho : Function.Injective o) (ha : Pure o I A) (hb : Pure o I B)
    (hd : Inside o (active I) D) :
    Aᵀ * D * B = vacEval V (Aᵀ * D * B) • emptyAt (active I) := by
  have he := (ha.gram_local hb hd).compress ho
  have ht : emptyAt (active I) * Aᵀ = Aᵀ := by simpa using congrArg Matrix.transpose ha.src
  rwa [← mul_assoc, ← mul_assoc, ht, mul_assoc, hb.src] at he

theorem Pure.isometry (ho : Function.Injective o) (ha : Pure o I A) :
    Aᵀ * A = vacNorm A ^ 2 • emptyAt (active I) := by
  have hi : Inside o (active I) 1 := by intro i hi p X hx; simp
  rw [vnorm_sq]
  simpa using ha.gram ho ha hi

theorem Pure.norm_mul (ho : Function.Injective o) (ha : Pure o I A) (B : Op V) :
    vacNorm (A * B) = vacNorm A * vacNorm (emptyAt (active I) * B) := by
  apply le_antisymm
  all_goals
    have he : vacNorm (A * B)^2 = (vacNorm A * vacNorm (emptyAt (active I) * B))^2 := by
      rw [vnorm_sq, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, ha.isometry ho,
        smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul, mul_pow, vnorm_sq (emptyAt _ * _),
        transpose_mul, emptyAt_trans, mul_assoc, ← mul_assoc (emptyAt _), emptyAt_sq]
    first
    | exact le_of_sq_le_sq he.le (mul_nonneg (vnorm_nn _) (vnorm_nn _))
    | exact le_of_sq_le_sq he.ge (vnorm_nn _)

theorem Pure.iff_col_zero (ho : Function.Injective o) (ha : Pure o I A) :
    vacNorm A = 0 ↔ A = 0 := by
  constructor
  · intro h
    apply mat_vanish
    simp [ha.isometry ho,h]
  · rintro rfl; exact vnorm_zero

end Kondo
