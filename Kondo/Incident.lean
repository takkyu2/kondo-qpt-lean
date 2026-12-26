module

public import Kondo.LocalColumn

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {z r a : ℝ} {C : Table V} {X : Op V}

theorem right_P (I : Pattern V) (i : V) :
    block I * P i = if I i = 0 then block I else 0 := block_partAt I i 0

theorem control_vac_excited (hw : Factor w) (i : V) : Control w (1 - P i) 1 := by
  intro A
  rw [one_mul]
  refine sum_le_sum fun I _ => ?_
  rw [← mul_assoc,mul_sub,mul_one,right_P]
  split
  · rw [sub_self,zero_mul,vnorm_zero,mul_zero]
    exact mul_nonneg (hw.nn _) (vnorm_nn _)
  · rw [sub_zero]

theorem Control.commutator (hw : Factor w) (hx : Control w X a) (i : V) :
    Control w (comm X (P i)) a := by
  apply Control.by_col hw
  intro I A ha
  rw [← gauge_col w ha]
  have he : P i * A = if I i = 0 then A else 0 := by
    conv_lhs => rw [← ha]
    rw [← mul_assoc,P_block]; split <;> simp [ha]
  rw [comm,sub_mul,mul_assoc,he,mul_assoc]
  split
  · have ht := control_vac_excited hw i (X*A)
    rw [one_mul,sub_mul,one_mul] at ht
    exact ht.trans (hx A)
  · rw [mul_zero,zero_sub,← neg_one_smul ℝ,gauge_scale,abs_neg,abs_one,one_mul]
    have ht := control_P hw i (X*A)
    rw [one_mul] at ht
    exact ht.trans (hx A)

theorem inside_incident (ho : Function.Injective o) (i j k : V) :
    Inside o {i,j} (comm (bond o i j) (P k)) := by
  have hb := inside_bond ho i j
  by_cases h : k ∈ ({i,j} : Finset V)
  · have hp := Inside.site ho evenP h
    exact (hb.mul hp).sub (hp.mul hb)
  have he : bond o i j * P k = P k * bond o i j := hb k h _ _ (even_graded evenP)
  rw [comm,he,sub_self]
  intro x hx p A ha; simp

theorem dressed_incident (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w)
    (hs : ∀ i j, J i j = J j i) (hz : ∀ i, (∑ j, |J i j|) ≤ z)
    (hr : 0 ≤ r) (hm : ∀ i, node w C i ≤ r)
    (ha : 0 ≤ a) (hx : ∀ i j, Control w (bond o i j) a) (k : V) :
    gaugeSum w (dressed C (comm (kinetic o J) (P k))) ≤ z * ((1+r)^4 * a) := by
  simp only [kinetic_bond o hs,comm_sum,comm_smul,dressed,dress_sum,dress_smul]
  have he : z * ((1+r)^4 * a) = z * (({k}:Finset V).card:ℝ) * ((1+r)^4 * a) := by simp
  rw [he]
  apply sum_scoped hw hs hz {k} (by positivity)
  · intro i j _
    exact (control_dressed ho h hw hr hm (inside_incident ho i j k).exterior
      ((hx i j).commutator hw k) ha).vacuum hw
  · intro i j hi hj
    have hk : k ∉ ({i,j}:Finset V) := by simp_all [eq_comm]
    have ht : bond o i j * P k = P k * bond o i j :=
      inside_bond ho i j k hk _ _ (even_graded evenP)
    simp [comm,ht,dress]

end Kondo
