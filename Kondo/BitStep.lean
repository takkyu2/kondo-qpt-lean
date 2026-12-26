module

public import Kondo.TagStage

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {I T : Type} [Fintype I] [DecidableEq I] [Fintype T] {o : T → ℕ}

variable {D : Type} [Fintype D] {A : T → Matrix D D ℝ} {B : Matrix D I ℝ}
  {R : Bits T → Matrix D I ℝ} {x y : Bits T} {i j : T}

theorem drop (hi : x i = true) : count (flip i x) + 1 = count x := by
  simpa only [hi,↓reduceIte,add_zero] using count_flip x i

theorem step_induction (P : Bits T → Prop) (h0 : P (down T))
    (hs : ∀ (x : Bits T) i, x i = true → P (flip i x) → P x) (x : Bits T) : P x := by
  suffices h : ∀ n, ∀ y : Bits T, count y ≤ n → P y from h (count x) x le_rfl
  intro n
  induction n with
  | zero => intro y hy; rwa [count_zero (Nat.eq_zero_of_le_zero hy)]
  | succ n ih =>
    intro y hy
    by_cases hz : count y = 0
    · rwa [count_zero hz]
    obtain ⟨i,hi⟩ := Fold.count_pos (Nat.pos_of_ne_zero hz)
    exact hs y i hi (ih _ (by have := drop hi; omega))

omit [Fintype I] [DecidableEq I] in
theorem exchange_bits (ho : Function.Injective o)
    (ha : ∀ i j, A i * A j = -(A j * A i)) (hij : i ≠ j) (x : Bits T)
    (M : Matrix D I ℝ) :
    before o i x • (A i * (before o j (flip i x) • (A j*M))) =
    before o j x • (A j * (before o i (flip j x) • (A i*M))) := by
  simp only [before_flip,Matrix.mul_smul,smul_smul,← Matrix.mul_assoc]
  rw [ha i j,Matrix.neg_mul]
  rcases lt_or_gt_of_ne (ho.ne hij) with h|h <;>
    simp only [h,not_lt.mpr h.le,↓reduceIte,neg_mul,one_mul,mul_neg,neg_smul,
      smul_neg,neg_neg,mul_comm (before o i x)]

omit [Fintype I] [DecidableEq I] in
theorem ladder_eq (ho : Function.Injective o)
    (ha : ∀ i j, A i * A j = -(A j * A i))
    (hi : x i = true) (hj : x j = true)
    (h : ∀ y, count y < count x → ∀ k, y k = true →
      R y = before o k y • (A k * R (flip k y))) :
    before o i x • (A i * R (flip i x)) = before o j x • (A j * R (flip j x)) := by
  by_cases he : i=j
  · subst j; rfl
  rw [h _ (Nat.lt_of_succ_le (drop hi).le) j (by rw [flip_there (Ne.symm he),hj]),
      h _ (Nat.lt_of_succ_le (drop hj).le) i (by rw [flip_there he,hi]),
      flip_commute he,exchange_bits ho ha he]

end Pulse

end Kondo
