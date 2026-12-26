module

public import Kondo.Product

@[expose] public section

noncomputable section

open Classical Matrix Finset
open NormedSpace

namespace Kondo

variable {V : Type} [Fintype V] {A B X : Op V}

/-- Similarity by the exponential of a sum of commuting creation operators. -/
def dress (A X : Op V) : Op V := exp (-A) * X * exp A

theorem exp_cancel (A : Op V) : exp (-A) * exp A = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left, neg_add_cancel, exp_zero]

theorem exp_cancel' (A : Op V) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right, add_neg_cancel, exp_zero]

theorem exp_short (h : A * A = 0) : exp A = 1 + A := by
  simp only [NormedSpace.exp_eq_tsum ℝ]
  rw [tsum_eq_sum (s := range 2)]
  · simp [sum_range_succ]
  · intro k hk
    have hk2 : 2 ≤ k := le_of_not_gt (mt mem_range.mpr hk)
    rw [pow_eq_zero_of_le hk2 (by rw [sq, h]), smul_zero]

theorem dress_short (h : A * A = 0) (X : Op V) :
    dress A X = (1-A) * X * (1+A) := by
  have hn : (-A) * (-A) = 0 := by simpa using h
  rw [dress, exp_short hn, exp_short h, sub_eq_add_neg]

@[simp] theorem dress_zero (X : Op V) : dress 0 X = X := by simp [dress]

theorem dress_fixed (h : Commute A X) : dress A X = X := by
  rw [dress, h.neg_left.exp_left.eq, mul_assoc, exp_cancel, mul_one]

theorem dress_join (h : Commute A B) (X : Op V) :
    dress (A+B) X = dress A (dress B X) := by
  rw [dress, dress, dress, neg_add, Matrix.exp_add_of_commute _ _ h.neg_left.neg_right,
    add_comm A B, Matrix.exp_add_of_commute _ _ h.symm]
  simp only [mul_assoc]

theorem dress_add (A X Y : Op V) : dress A (X+Y) = dress A X + dress A Y := by
  simp [dress,mul_add,add_mul]

theorem dress_smul (A X : Op V) (t : ℝ) : dress A (t • X) = t • dress A X := by
  simp [dress]

theorem dress_sum {D : Type} (A : Op V) (s : Finset D) (f : D → Op V) :
    dress A (∑ i ∈ s, f i) = ∑ i ∈ s, dress A (f i) := by
  simp only [dress, Finset.mul_sum, Finset.sum_mul]

theorem dress_algebra (A : Op V)
    (h : Commute A B) (hc : Commute B X) : Commute B (dress A X) :=
  ((h.symm.neg_right.exp_right.mul_right hc).mul_right h.symm.exp_right)

theorem dress_linear (h : A * A = 0) {e : ℝ}
    (hc : X*A - A*X = e • A) : dress A X = X + e • A := by
  rw [dress_short h, sub_mul, one_mul, mul_add, mul_one, sub_mul, mul_assoc,
    show X * A = e • A + A * X from sub_eq_iff_eq_add.mp hc,
    mul_add, mul_smul_comm, h, smul_zero, zero_add, ← mul_assoc A A, h, zero_mul]
  abel

end Kondo
