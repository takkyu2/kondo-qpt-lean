module

public import Kondo.Pure

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {S R : Finset V} {A B D : Op V}

/-- Even operators confined to S, characterized by their exterior commutants. -/
def Inside (o : V → ℕ) (S : Finset V) (A : Op V) : Prop :=
  ∀ i ∉ S, ∀ p X, Graded p X → A * place o i p X = place o i p X * A

theorem Inside.add (ha : Inside o S A) (hb : Inside o S B) : Inside o S (A+B) := by
  intro i hi p X hx
  rw [add_mul, mul_add, ha i hi p X hx, hb i hi p X hx]

theorem Inside.sub (ha : Inside o S A) (hb : Inside o S B) : Inside o S (A-B) := by
  intro i hi p X hx
  rw [sub_mul, mul_sub, ha i hi p X hx, hb i hi p X hx]

theorem Inside.smul (ha : Inside o S A) (a : ℝ) : Inside o S (a • A) := by
  intro i hi p X hx
  rw [smul_mul_assoc, mul_smul_comm, ha i hi p X hx]

theorem Inside.mul (ha : Inside o S A) (hb : Inside o S B) : Inside o S (A*B) := by
  intro i hi p X hx
  rw [mul_assoc, hb i hi p X hx, ← mul_assoc, ha i hi p X hx, mul_assoc]

theorem Inside.mono (ha : Inside o S A) (h : S ⊆ R) : Inside o R A :=
  fun i hi => ha i (mt (@h i) hi)

theorem Inside.site (ho : Function.Injective o) {Y : Atom} (hy : EvenLocal Y) {j : V}
    (hj : j ∈ S) : Inside o S (atSite j Y) := by
  intro i hi p X hx
  have h : j ≠ i := ne_of_mem_of_not_mem hj hi
  simpa using place_swap o ho h (even_graded hy) hx

theorem Inside.emptyAt (ho : Function.Injective o) (S : Finset V) :
    Inside o S (Kondo.emptyAt S) := by
  induction S using Finset.induction_on with
  | empty => intros i hi p X hx; simp
  | @insert i s _ ih =>
    rw [emptyAt_insert]
    exact (Inside.site ho evenP (mem_insert_self _ _)).mul (ih.mono (subset_insert _ _))

theorem Inside.exterior (ha : Inside o S A) : Exterior o S A := by
  intro i hi a
  exact (ha i hi _ _ (stepUp_graded a)).symm

theorem Inside.compl (ha : Inside o S A) :
    A * Kondo.emptyAt Sᶜ = Kondo.emptyAt Sᶜ * A := by
  have hh (t : Finset V) (ht : t ⊆ Sᶜ) :
      A * Kondo.emptyAt t = Kondo.emptyAt t * A := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t _ ih =>
      have hi := Finset.mem_compl.mp (ht (mem_insert_self i t))
      have hc : A * P i = P i * A := ha i hi _ _ (even_graded evenP)
      rw [emptyAt_insert, ← mul_assoc, hc, mul_assoc, ih ((subset_insert i t).trans ht), mul_assoc]
  exact hh _ Subset.rfl

theorem Inside.compress (ho : Function.Injective o) (ha : Inside o S A) :
    Kondo.emptyAt S * A * Kondo.emptyAt S = vacEval V A • Kondo.emptyAt S := by
  have he := Inside.emptyAt ho S
  have h0 : Kondo.emptyAt S * Kondo.emptyAt Sᶜ = block 0 := by
    rw [emptyAt_union, union_compl, emptyAt_all]
  have h1 : Kondo.emptyAt Sᶜ * block 0 = block 0 := emptyAt_vac _
  have hw : Kondo.emptyAt S * A * block 0 = vacEval V A • block 0 := by
    conv_lhs => rw [← h1]
    rw [← mul_assoc, mul_assoc (Kondo.emptyAt S), ha.compl, ← mul_assoc, h0, vac_compress]
  have hm := ((he.mul ha).mul he).sub (he.smul (vacEval V A))
  have hz := separates o hm.exterior (by
    rw [sub_mul, smul_mul_assoc, mul_assoc, emptyAt_vac, hw, sub_self])
  rw [sub_mul, smul_mul_assoc, mul_assoc, emptyAt_sq, sub_eq_zero] at hz
  exact hz

end Kondo
