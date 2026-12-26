module

public import Kondo.Product

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V} {A : Op V}

theorem part_at_mul (i : V) (a b : Tag) :
    partAt i a * partAt i b = if a = b then partAt i a else 0 := by
  rw [partAt, partAt, ← lift_mul, part_mul]
  split <;> simp

theorem Pure.rise (ha : Pure o I A) {i : V} (hi : I i ≠ 0) (a : Tag) :
    partAt i a * A = if I i = a then A else 0 := by
  by_cases h : I i = a
  · subst a; simp [ha.dst i hi]
  conv_lhs => rw [← ha.dst i hi]
  rw [← mul_assoc, part_at_mul]
  simp [h,Ne.symm h]

theorem Pure.off (ha : Pure o I A) {i : V} (hi : I i = 0) {X : Atom} (hx : EvenLocal X) :
    A * atSite i X = atSite i X * A := by
  simpa using ha.away i hi _ _ (even_graded hx)

theorem Pure.eigen_local (ha : Pure o I A) (i : V) (a : Tag) (h : a ≠ 0) :
    partAt i a * A - A * partAt i a = if I i = a then A else 0 := by
  by_cases hi : I i = 0
  · have he : A * partAt i a = partAt i a * A := ha.off hi (part_even a)
    rw [he,sub_self]
    simp [hi,Ne.symm h]
  · have he : P i * partAt i a = 0 := by
      rw [← partAt_zero, part_at_mul]; simp [Ne.symm h]
    have hh : A * partAt i a = 0 := by
      conv_lhs => lhs; rw [← ha.leg hi]
      rw [mul_assoc,he,mul_zero]
    rw [hh,sub_zero,ha.rise hi]

theorem Pure.eigen_count (ha : Pure o I A) (a : Tag) (h : a ≠ 0) :
    (∑ i, partAt i a) * A - A * (∑ i, partAt i a) = ((modes I a).card : ℝ) • A := by
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ha.eigen_local _ a h,
    ← Finset.sum_filter, sum_const, modes, Nat.cast_smul_eq_nsmul]

theorem Pure.eigen (ha : Pure o I A) (g u : ℝ) :
    atomic V g u * A - A * atomic V g u = level I g u • A := by
  have ht := ha.eigen_count 1 (by decide)
  have hq := ha.eigen_count 2 (by decide)
  simp only [partAt_one] at ht
  simp only [partAt_two] at hq
  rw [atomic, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
    add_sub_add_comm, ← smul_sub, ← smul_sub, ht, hq, level, cost, tCount, qCount]
  module

theorem Pure.no_square (ha : Pure o I A) (hn : I ≠ 0) : A * A = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact ha.overlap ha hi hi

theorem Pure.sign_inside (ha : Pure o I A) (he : signPat I = 1) :
    Inside o (active I) A := by
  intro i hi p X hx
  have hh : I i = 0 := by simpa using hi
  simpa [he] using ha.away i hh p X hx

end Kondo
