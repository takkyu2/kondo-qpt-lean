module

public import Kondo.Dress
public import Kondo.EigenOp

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

abbrev Table (V : Type) := Pattern V → Op V
structure Cluster {V : Type} [Fintype V] (o : V → ℕ) (C : Table V) : Prop where
  pure : ∀ I, Pure o I (C I)
  even : ∀ I, signPat I ≠ 1 → C I = 0
  nil : C 0 = 0

variable {V : Type} [Fintype V] {o : V → ℕ} {C D : Table V}

theorem Cluster.zero (o : V → ℕ) : Cluster o 0 :=
  ⟨fun I => Pure.zero o I, fun _ _ => rfl, rfl⟩

theorem Cluster.add (h : Cluster o C) (k : Cluster o D) : Cluster o (C+D) :=
  ⟨fun i => (h.pure i).add (k.pure i), fun i hi => by simp [h.even i hi,k.even i hi],
    by simp [h.nil,k.nil]⟩

theorem Cluster.smul (h : Cluster o C) (a : ℝ) : Cluster o (a • C) :=
  ⟨fun i => (h.pure i).smul a, fun i hi => by simp [h.even i hi], by simp [h.nil]⟩

theorem Cluster.sub (h : Cluster o C) (k : Cluster o D) : Cluster o (C-D) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Cluster.out (h : Cluster o C) (I : Pattern V) : Exterior o ∅ (C I) := by
  by_cases hi : signPat I = 1
  · exact (h.pure I).exterior hi
  · rw [h.even I hi]
    intro i _ a; simp

theorem Cluster.inside (h : Cluster o C) (I : Pattern V) : Inside o (active I) (C I) := by
  by_cases hi : signPat I = 1
  · exact (h.pure I).sign_inside hi
  · rw [h.even I hi]
    intro i hi p X hx; simp

theorem Cluster.no_square (h : Cluster o C) (I : Pattern V) : C I * C I = 0 := by
  by_cases hi : I = 0
  · simp [hi,h.nil]
  exact (h.pure I).no_square hi

theorem Cluster.comm (ho : Function.Injective o) (h : Cluster o C) (k : Cluster o D)
    (I J : Pattern V) : Commute (C I) (D J) := (h.pure I).comm ho (k.out J)

theorem Cluster.partial_comm (ho : Function.Injective o) (h : Cluster o C) (k : Cluster o D)
    (s t : Finset (Pattern V)) :
    Commute (∑ I ∈ s, C I) (∑ J ∈ t, D J) := by
  change _ * _ = _ * _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro I _
  rw [Finset.sum_mul, Finset.mul_sum]
  exact sum_congr rfl fun J _ => (Cluster.comm ho h k I J).eq

theorem Cluster.single_comm (ho : Function.Injective o) (h : Cluster o C)
    (I : Pattern V) (s : Finset (Pattern V)) : Commute (C I) (∑ J ∈ s, C J) := by
  simpa using Cluster.partial_comm ho h h {I} s

theorem Cluster.sum_out (h : Cluster o C) (s : Finset (Pattern V)) :
    Exterior o ∅ (∑ I ∈ s, C I) := by
  intro i hi a
  simp only [Finset.mul_sum, Finset.sum_mul, fun I => h.out I i hi a]

theorem Cluster.root_square (h : Cluster o C) {s : Finset (Pattern V)}
    (i : V) (hs : ∀ I ∈ s, I i ≠ 0) : (∑ I ∈ s, C I) * (∑ I ∈ s, C I) = 0 := by
  rw [Finset.sum_mul]
  apply sum_eq_zero
  intro I hi
  rw [Finset.mul_sum]
  exact sum_eq_zero fun J hj => (h.pure I).overlap (h.pure J) (hs I hi) (hs J hj)

theorem Cluster.atomic (ho : Function.Injective o) (h : Cluster o C)
    (s : Finset (Pattern V)) (g u : ℝ) :
    dress (∑ I ∈ s, C I) (Kondo.atomic V g u) =
      Kondo.atomic V g u + ∑ I ∈ s, level I g u • C I := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert I s hi ih =>
    have hc : Commute (C I) (∑ J ∈ s, level J g u • C J) := by
      change _ * _ = _ * _
      rw [Finset.mul_sum, Finset.sum_mul]
      exact sum_congr rfl fun J _ => by
        rw [mul_smul_comm, smul_mul_assoc, (Cluster.comm ho h h I J).eq]
    rw [sum_insert hi, sum_insert hi, dress_join (Cluster.single_comm ho h I s), ih, dress_add,
      dress_fixed hc, dress_linear (h.no_square I) ((h.pure I).eigen g u), add_assoc]

theorem Cluster.extract (ho : Function.Injective o) (h : Cluster o C)
    (I : Pattern V) : piece o I (∑ J, C J) = C I := by
  apply Pure.unique ho (piece_pure o ho _ _) (h.pure I)
  rw [piece_column, Finset.mul_sum, Finset.sum_mul, sum_eq_single I]
  · rw [mul_assoc, (h.pure I).on_vac]
  · intro J _ hj
    rw [mul_assoc]
    conv_lhs => rhs; rw [← (h.pure J).on_vac]
    rw [← mul_assoc, block_orth (Ne.symm hj), zero_mul]
  · simp

end Kondo
