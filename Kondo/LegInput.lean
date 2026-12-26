module

public import Kondo.PairGram

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


/-- One leg with its normalized marginals, leaving the second endpoint free. -/
structure LegInput (i j : V) (A : Op V) (a : ℝ) : Prop where
  free : ∀ {X : Atom}, EvenLocal X → A * atSite j X = atSite j X * A
  gram : ∀ m n, Aᵀ * atSite i (mGram 1 m n) * A =
    if m = n then Aᵀ * A else 0
  back : ∀ m n, Aᵀ * atSite i (mGram singlet m n) * A =
    if m = n then a • (Aᵀ * A) else 0

theorem pure_input (ho : Function.Injective o) (hη : η i ≠ 0)
    (hp : Pure o I A) (ha : Scalar η A) (hi : I i ≠ 0) (hj : I j = 0) :
    LegInput i j A (if I i = 2 then 1/4 else 0) where
  free := hp.off hj
  gram m n := by
    rw [hp.reduced ho hη ha hi (mGram_even even_id m n),mean_mGram]
    split <;> simp
  back m n := by
    rw [hp.reduced ho hη ha hi (mGram_even evenP m n),mean_mGram_P]
    split <;> simp

theorem vac_input (h : i ≠ j) : LegInput i j (P i) 0 where
  free := fun {_} _ => disjoint_sites h _ _
  gram m n := by
    rw [P_trans,P_sq,P,← lift_mul,← lift_mul,mGram,mul_one,maj0_gram]
    split <;> simp
  back m n := by
    rw [P_trans,P,← lift_mul,singlet_mGram_singlet]
    simp

variable {a r : ℝ}

theorem LegInput.sandwich (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) (hy : EvenLocal Y) (hz : EvenLocal Z)
    (he : ∀ m n, Aᵀ * atSite i (mGram Y m n) * A =
      if m = n then r • (Aᵀ * A) else 0) :
    Aᵀ * (bond o i j * (atSite i Y * atSite j Z) * bond o i j) * A =
      (1/4 : ℝ) • ∑ m : Leg, r • (Aᵀ * A * atSite j (mGram Z (opposite m) (opposite m))) := by
  rw [pair_gram ho h hy hz,mul_smul_comm,smul_mul_assoc,Finset.mul_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.mul_sum,Finset.sum_mul]
  simp only [mul_smul_comm,smul_mul_assoc,mul_assoc,← hd.free (mGram_even hz _ _)]
  simp only [← mul_assoc,he]
  rw [sum_eq_single m]
  · rw [ite_eq_left rfl,phase_sq,one_smul,smul_mul_assoc]
  · intro n _ hnm
    rw [ite_eq_right (Ne.symm hnm),zero_mul,smul_zero]
  · simp


theorem LegInput.noSite (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) (hy : EvenLocal Y)
    (he : ∀ m n, Aᵀ * atSite i (mGram Y m n) * A =
      if m = n then r • (Aᵀ * A) else 0) :
    Aᵀ * (bond o i j * atSite i Y * bond o i j) * A = r • (Aᵀ * A) := by
  have e := hd.sandwich ho h hy even_id he
  simp only [lift_one,mul_one,mGram_diag,sum_const,card_univ,Leg,
    Fintype.card_prod,Fintype.card_bool] at e
  rw [e]
  module

theorem lift_sum {D : Type} (s : Finset D) (j : V) (f : D → Atom) :
    atSite j (∑ m ∈ s, f m) = ∑ m ∈ s, atSite j (f m) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert b s hb ih => rw [sum_insert hb,sum_insert hb,lift_add,ih]

theorem LegInput.onSite (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) (hy : EvenLocal Y)
    (he : ∀ m n, Aᵀ * atSite i (mGram Y m n) * A =
      if m = n then r • (Aᵀ * A) else 0) :
    Aᵀ * (bond o i j * (atSite i Y * P j) * bond o i j) * A =
    (r/4) • (Aᵀ * A * Q j) := by
  rw [P,hd.sandwich ho h hy evenP he,← Finset.smul_sum,← Finset.mul_sum,← lift_sum,
    mGram_opp_sum,smul_smul,show 1/4*r = r/4 by ring,Q]

theorem LegInput.full (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) : Aᵀ * (bond o i j * bond o i j) * A = Aᵀ * A := by
  simpa using hd.noSite (r := 1) ho h even_id (by simpa using hd.gram)

theorem LegInput.left (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) : Aᵀ * (bond o i j * P i * bond o i j) * A = a • (Aᵀ * A) :=
  hd.noSite ho h evenP hd.back

theorem LegInput.right (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) : Aᵀ * (bond o i j * P j * bond o i j) * A =
    (1/4 : ℝ) • (Aᵀ * A * Q j) := by
  simpa using hd.onSite (r := 1) ho h even_id (by simpa using hd.gram)

theorem LegInput.both (hd : LegInput i j A a) (ho : Function.Injective o)
    (h : i ≠ j) : Aᵀ * (bond o i j * (P i * P j) * bond o i j) * A =
    (a/4) • (Aᵀ * A * Q j) :=
  hd.onSite ho h evenP hd.back

end Kondo
