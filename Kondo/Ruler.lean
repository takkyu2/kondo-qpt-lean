module

public import Kondo.Tilt

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Mirror

variable {m n h : ℕ} {r : Period m} {x y : Panel m n}

variable (hn : n+3 = 4*m+6+h) (a : Axis)

theorem count_top :
    (∑ x : Panel m n, if topRow x = 0 then (12:ℝ) else 0) = 24 * ((n:ℝ)+3) := by
  simp [Fintype.sum_prod_type,topRow,add_eq_zero_iff_eq_neg]
  ring

theorem rim_bound (hh : h ≤ 3) (f : Honey n → ℝ) (hf : ∀ i, f i ≤ 12)
    (hr : ∀ x, topRow x ≠ 0 → f (chart hn a (.inl x)) = 0) :
    (∑ i, f i) ≤ 96*((n:ℝ)+3) := by
  rw [← Equiv.sum_comp (chart hn a),Fintype.sum_sum_type]
  have hp (x : Panel m n) :
      f (chart hn a (.inl x)) ≤ if topRow x = 0 then 12 else 0 := by
    split
    · apply hf
    · exact le_of_eq (hr x ‹_›)
  apply le_trans (add_le_add (sum_le_sum (fun x _ => hp x))
    (sum_le_sum (fun y _ => hf (chart hn a (.inr y)))))
  rw [count_top,sum_const,card_univ,nsmul_eq_mul]
  simp only [Fringe,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,ZMod.card,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  have hu : (h:ℝ) ≤ 3 := by exact_mod_cast hh
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Mirror

end Kondo
