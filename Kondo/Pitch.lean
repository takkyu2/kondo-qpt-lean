module

public import Kondo.Tilt

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable (hn : n+3 = 4*m+6+h) (a : Axis)

theorem full_row (x : Panel m n) (ht : topRow x ≠ 0) (y : Honey n) :
    stripK hn a 1 (chart hn a (.inl x)) y = honeyJ n (chart hn a (.inl x)) y := by
  rw [honeyJ,bonds,← Equiv.sum_comp (orient a x)]
  have hw (d : Axis) : link 0 1 x d = 1 := by simp [link,bar,ht]
  obtain ⟨z,rfl⟩ := (chart hn a).surjective y
  simp only [stripK,extendK,Equiv.symm_apply_apply,
    ← bond_chart hn a _ (x := x) (Or.inr ht),(chart hn a).injective.eq_iff]
  cases z with
  | inr w => simp [idle]
  | inl w =>
    simp only [idle,Sum.elim_inl,netJ,bonds,hw,Sum.inl.injEq]

theorem strip_sq (x : Honey n) : (∑ y, (stripK hn a 1 x y)^2) ≤ 3 := by
  obtain ⟨z,rfl⟩ := (chart hn a).surjective x
  cases z with
  | inr w => simp [zero_row]
  | inl w =>
    rw [← Equiv.sum_comp (chart hn a),Fintype.sum_sum_type]
    simp only [stripK,extendK,Equiv.symm_apply_apply,idle,Sum.elim_inl,Sum.elim_inr,
      zero_pow (by decide : (2:ℕ) ≠ 0),sum_const_zero,add_zero]
    have hu (d : Axis) : (link 0 1 w d)^2 = 1 := by unfold link bar; split_ifs <;> norm_num
    rw [netJ,bonds_sq visit _ w (visit_inj w) hu]
    norm_num

theorem side_sum (p : Honey n → ℝ) :
    edges (stripK hn a 0) p ≤ ∑ i, sideRow a p i := by
  apply sum_le_sum
  intro i _
  change rowEnergy _ _ i ≤ _
  obtain ⟨z,rfl⟩ := (chart hn a).surjective i
  cases z with
  | inr w =>
    apply le_trans _ (side_nonneg _ _ _)
    simp [rowEnergy,zero_row]
  | inl w => exact le_of_eq (side_exact hn a w p)

theorem equal_row (x : Panel m n) (ht : topRow x ≠ 0) (p : Honey n → ℝ)
    (hp : ∀ i j, Tracks (stripK hn a 1) (stripK hn a 0) honeyColor i j → p i = p j) :
    rowEnergy (honeyJ n) p (chart hn a (.inl x)) =
      rowEnergy (stripK hn a 0) p (chart hn a (.inl x)) := by
  have he : rowEnergy (honeyJ n) p (chart hn a (.inl x)) =
      rowEnergy (stripK hn a 1) p (chart hn a (.inl x)) := by
    simp only [rowEnergy,full_row hn a x ht]
  rw [he,net_row,net_row]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : d = 0
  · subst d; rw [hp _ _ (strip_tracks hn a x),sub_self,mul_zero,mul_zero]
  simp [link,hd]

end Mirror

end Kondo
