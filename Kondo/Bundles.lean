module

public import Kondo.Fan

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B C F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}


theorem tag_live {a : Tag} (ha : a ≠ 0) : a = 1 ∨ a = 2 := by
  fin_cases a <;> simp_all

theorem tag_blank {a : Tag} (ha : a ≠ 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp_all

@[simp] theorem units_zero : units 0 = 0 := by norm_num [units,fee]
@[simp] theorem units_T : units 1 = 4/3 := by norm_num [units,fee]
@[simp] theorem units_Q : units 2 = 1 := by norm_num [units,fee]

theorem Cover.front (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 0) (hj : I j = 0) :
    Paid d o i j F I A (units (I i)*d.single) := by
  rcases tag_live hi with he|he
  · apply Paid.mono v.toValid (hc.T0 v.toValid ho h ha he hj)
    rw [he,units_T]
    have hq := v.oneT
    rw [mul_div_assoc] at hq
    linarith only [hq]
  · apply Paid.mono v.toValid (hc.Q0 v ho h ha he hj)
    rw [he,units_Q,one_mul]
    exact v.mix_le

theorem Cover.extraT (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 0) (hj : I j = 1) (hf : Independent o i j I A) :
    Paid d o i j F I A (units (I i)*(12/5)) := by
  rcases tag_live hi with he|he
  · apply Paid.mono v.toValid (hc.TT_free v.toValid ho h ha he hj hf)
    rw [he,units_T]
    have ht := v.coarseTT
    unfold Tariff.costT at ht
    rw [mul_div_assoc] at ht
    linarith only [ht]
  · apply Paid.mono v.toValid (hc.QT_free v ho h ha he hj hf)
    rw [he,units_Q,one_mul]
    linarith only [v.coarseT]

theorem Cover.extraQ (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 0) (hj : I j = 2) (hf : Independent o i j I A) :
    Paid d o i j F I A (units (I i)*d.indie) := by
  rcases tag_live hi with he|he
  · apply Paid.mono v.toValid
      (hc.usual_rev.QT_free v ho h.symm ha hj he (hf.flip h)).flip
    rw [he,units_T]
    linarith only [v.oneQT]
  · rw [he,units_Q,one_mul]
    exact hc.QQ_free v ho h ha he hj hf

theorem Cover.separate (hc : Cover d i j F (usual d s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 0) (hj : I j ≠ 0) (hf : Independent o i j I A) :
    Paid d o i j F I A (units (I i)*units (I j)*d.indie) := by
  rcases tag_live hi with he|he
  · rcases tag_live hj with hl|hl
    · apply Paid.mono v.toValid (hc.TT_free v.toValid ho h ha he hl hf)
      rw [he,hl,units_T]
      have ht := v.oneTT
      unfold Tariff.costT at ht
      rw [mul_div_assoc] at ht
      linarith only [ht]
    · rw [hl,units_Q,mul_one]
      exact hc.extraQ v ho h ha hi hl hf
  rw [he,units_Q,one_mul]
  exact (hc.usual_rev.extraQ v ho h.symm ha hj he (hf.flip h)).flip

theorem Cover.front_skip (hc : Cover d i j F (once s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (_hi : I i ≠ 0) (hj : I j = 0) : Paid d o i j F I A (units (I i)*(1/2)) := by
  by_cases he : I i = 2
  · rw [he,units_Q,one_mul]
    exact hc.Q0_hide v ho h ha he hj
  exact (hc.noQQ v ho h ha he (by simp [hj]) rfl).mono v
    (mul_nonneg (units_nn _) (by norm_num))

theorem Cover.right_skip (hc : Cover d i j F (once s)) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i = 0) : Paid d o i j F I A 0 := by
  by_cases he : I j = 2
  · exact (hc.swap.noMix v ho h.symm ha he (by simp [hi]) rfl rfl).flip
  exact hc.noQQ v ho h ha (by simp [hi]) he rfl

theorem Cover.both_skip (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (_hi : I i ≠ 0) (hj : I j ≠ 0) :
    Paid d o i j F I A (units (I i)*(49/20)) := by
  by_cases he : I i = 2
  · rw [he,units_Q,one_mul]
    rcases tag_live hj with hl|hl
    · exact hc.QT_hide v ho h ha he hl
    exact hc.QQ_hide v ho h ha he hl
  have hh : Paid d o i j F I A 0 := by
    by_cases hl : I j = 2
    · exact (hc.swap.noMix v.toValid ho h.symm ha hl he rfl rfl).flip
    exact hc.noQQ v.toValid ho h ha he hl rfl
  exact hh.mono v.toValid (mul_nonneg (units_nn _) (by norm_num))

theorem Cover.separate_skip (hc : Cover d i j F (once s)) (v : d.Band s)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (_hi : I i ≠ 0) (hj : I j ≠ 0) (hf : Independent o i j I A) :
    Paid d o i j F I A (units (I i)*units (I j)*1) := by
  by_cases he : I i = 2
  · rw [he,units_Q,one_mul,mul_one]
    rcases tag_live hj with hl|hl
    · rw [hl,units_T]
      exact hc.QT_hide_free v ho h ha he hl hf
    rw [hl,units_Q]
    exact hc.QQ_hide_free v ho h ha he hl hf
  have hh : Paid d o i j F I A 0 := by
    by_cases hl : I j = 2
    · exact (hc.swap.noMix v.toValid ho h.symm ha hl he rfl rfl).flip
    exact hc.noQQ v.toValid ho h ha he hl rfl
  exact hh.mono v.toValid
    (mul_nonneg (mul_nonneg (units_nn _) (units_nn _)) zero_le_one)


theorem Cover.noTwo (hc : Cover d i j F twice) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (hi : I i ≠ 2) : Paid d o i j F I A 0 := by
  by_cases he : I j = 2
  · exact (hc.twice_rev.noMix v ho h.symm ha he hi rfl rfl).flip
  exact hc.noQQ v ho h ha hi he rfl

theorem Cover.two_paid (hc : Cover d i j F twice) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (_hi : I i ≠ 0) (_hj : I j ≠ 0) : Paid d o i j F I A (units (I i)*(1/d.y)) := by
  have hn := mul_nonneg (units_nn (I i)) (div_nonneg zero_le_one v.hy.le)
  by_cases he : I i = 2
  · by_cases hl : I j = 2
    · rw [he,units_Q,one_mul]
      exact hc.QQ_block v ho h ha he hl
    exact (hc.twice_rev.noTwo v ho h.symm ha hl).flip.mono v hn
  exact (hc.noTwo v ho h ha he).mono v hn

theorem Cover.two_separate (hc : Cover d i j F twice) (v : d.Valid)
    (ho : Function.Injective o) (h : i ≠ j) (ha : block I * A = A)
    (_hi : I i ≠ 0) (_hj : I j ≠ 0) (hf : Independent o i j I A) :
    Paid d o i j F I A (units (I i)*units (I j)*(1/(4*d.y))) := by
  have hn := mul_nonneg (mul_nonneg (units_nn (I i)) (units_nn (I j)))
    (div_nonneg zero_le_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) v.hy.le))
  by_cases he : I i = 2
  · by_cases hl : I j = 2
    · rw [he,hl,units_Q,one_mul,one_mul]
      exact hc.QQ_block_free v ho h ha he hl hf
    exact (hc.twice_rev.noTwo v ho h.symm ha hl).flip.mono v hn
  exact (hc.noTwo v ho h ha he).mono v hn

end Kondo
