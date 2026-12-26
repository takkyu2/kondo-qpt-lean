module

public import Kondo.QQPrice

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


def excess (d : Tariff) (i j : V) (I : Pattern V) (A : Op V) : ℝ :=
  if I i = 1 ∧ I j = 1 then
    d.slopeT - d.ell + d.coeffT * (quad A (tripCap i j)/vacNorm A^2)
  else if I i = 2 ∧ I j = 2 then
    d.slopeQ - d.ell + d.coeffQ * (quad A (etaCap i j)/vacNorm A^2)
  else 0

theorem Tariff.Valid.tangent_T (v : d.Valid) (hn : 0 < n)
    (he : a^2 ≤ 2*n^2 + t/3) :
    d.costT * a ≤ (d.slopeT + d.coeffT*(t/n^2))*n := by
  have h := hn
  have hh : 0 ≤ d.costT := by unfold Tariff.costT; have := v.hy; positivity
  have hh' : a*n ≤ ((8/5:ℝ)^2+2)/(2*(8/5))*n^2 + t/(6*(8/5)) := by
    norm_num
    linarith only [sq_nonneg (a - 8/5*n),he]
  apply le_of_mul_le_mul_right _ h
  apply le_trans (le_of_eq (mul_assoc d.costT a n))
  apply le_trans (mul_le_mul_of_nonneg_left hh' hh)
  unfold Tariff.slopeT Tariff.coeffT
  exact le_of_eq (by field_simp)

theorem Tariff.Valid.tangent_Q (v : d.Valid) (hn : 0 < n)
    (he : 2*a^2 = t) :
    d.base*a ≤ (d.slopeQ + d.coeffQ*(t/n^2))*n := by
  have hw := v.ht
  have hh : a*n ≤ d.tangent/2*n^2+t/(4*d.tangent) := by
    field_simp
    linarith only [sq_nonneg (a - d.tangent*n),he]
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hh v.base_nn).trans
  unfold Tariff.slopeQ Tariff.coeffQ
  exact le_of_eq (by field_simp)

theorem zero_gauge (w : Pattern V → ℝ) (ha : vacNorm A = 0) : gaugeSum w (B * A) = 0 := by
  have hh := vnorm_zero_iff.mp ha
  apply sum_eq_zero
  intro I _
  rw [vnorm_zero_iff.mpr (show block I * (B * A) * block 0 = 0 by
    rw [mul_assoc,mul_assoc,hh,mul_zero,mul_zero]),mul_zero]

theorem Paid.vanish (ha : vacNorm A = 0) : Paid d o i j F I A a := by
  rw [Paid,← mul_assoc,zero_gauge d.w ha,ha,mul_zero,mul_zero]

theorem Cover.TT_fan (hc : Cover d i j F (usual d s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 1) (hj : I j = 1) :
    Paid d o i j F I A (units (I i)*(d.ell+excess d i j I A)) := by
  have ht : T i * T j * A = A := by rw [mul_assoc,kept_T ha hj,kept_T ha hi]
  rcases (vnorm_nn A).eq_or_lt with hn|hn
  · exact Paid.vanish hn.symm
  have he := v.tangent_T hn (tt_dominated ho h ht)
  apply hc.single_price v ho h ha (by simp [hi]) (by simp [hj])
  simp [usual,Tariff.edge,rate,hi,hj,excess,units,fee]
  unfold Tariff.costT at he
  have hx := v.hx
  have hm := mul_le_mul_of_nonneg_right he (sq_nonneg d.x)
  rw [mul_right_comm ((3/4:ℝ)*d.y/d.x^2),div_mul_cancel₀ _ (pow_ne_zero _ hx.ne')] at hm
  linarith only [hm]

theorem Cover.QQ_fan (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 2) (hj : I j = 2) :
    Paid d o i j F I A (units (I i)*(d.ell+excess d i j I A)) := by
  rcases (vnorm_nn A).eq_or_lt with he|he
  · exact Paid.vanish he.symm
  have ht := (QQ_fraction ho h (A := A)
    (by rw [mul_assoc,kept_Q ha hj,kept_Q ha hi])).2.1
  rw [Paid,mul_left_comm]
  apply (hc.QQ_full v ho h ha hi hj).trans
  apply mul_le_mul_of_nonneg_left _ (v.nonneg _)
  apply (mul_le_mul_of_nonneg_right v.qq_max (vnorm_nn _)).trans
  apply (v.tangent_Q he ht).trans
  simp [hi,hj,excess,units,fee]
  exact le_of_eq (by ring)

theorem Cover.fan (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 0) (hj : I j ≠ 0) :
    Paid d o i j F I A (units (I i)*(d.ell+excess d i j I A)) := by
  have tag {a : Tag} (he : a ≠ 0) : a = 1 ∨ a = 2 := by
    fin_cases a <;> simp_all
  rcases tag hi with he|he <;> rcases tag hj with hf|hf
  · exact hc.TT_fan v.toValid ho h ha he hf
  · apply Paid.mono v.toValid (hc.usual_rev.QT v ho h.symm ha hf he).flip
    simp [he,hf,units,fee,excess]
    linarith [v.ell_nn]
  · apply Paid.mono v.toValid (hc.QT v ho h ha he hf)
    simp [he,hf,units,fee,excess]
  · exact hc.QQ_fan v ho h ha he hf

end Kondo
