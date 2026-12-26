module

public import Kondo.Penalty

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {X Y D R : Op V} {I : Pattern V} {d u b a t g : ℝ}

theorem block_atomic (I : Pattern V) (g u : ℝ) :
    block I * atomic V g u = level I g u • block I := by
  simpa only [transpose_mul, block_trans, transpose_smul,
    show (atomic V g u)ᵀ = atomic V g u by simp [atomic,transpose_sum]]
    using congrArg Matrix.transpose (atomic_block I g u)

theorem Barrier.coordinate (h : Barrier D d u a) (hi : I ≠ 0) (hx : block I * X = X)
    (he : level I g u • X + D * X + Y = t • X) :
    (a-t+(g-d)*cost I) * vacNorm X ≤ vacNorm Y := by
  rcases (vnorm_nn X).eq_or_lt with hz | hp
  · rw [← hz, mul_zero]; exact vnorm_nn Y
  apply le_of_mul_le_mul_left _ hp
  have hf := congrArg (fun A : Op V => vacEval V (Xᵀ * A)) he
  simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul, ← vnorm_sq] at hf
  have hb := h.2 I hi X hx
  have hcs := (abs_le.mp (vnorm_cs X Y)).1
  unfold level at hf hb
  linarith

theorem Barrier.row (h : Barrier D d u a) (hi : I ≠ 0)
    (he : (atomic V g u + D + R) * X = t • X) :
    (a-t+(g-d)*cost I) * vacNorm (block I * X) ≤ vacNorm (block I * (R * X)) := by
  apply h.coordinate hi (by rw [← mul_assoc, block_sq])
  conv_rhs => rw [← mul_smul_comm, ← he]
  rw [ add_mul, add_mul, mul_add, mul_add, ← mul_assoc (block I)
    (atomic _ _ _), block_atomic, smul_mul_assoc, ← mul_assoc (block I) D,
    ← h.1, mul_assoc D]

theorem quotient_bound (w : Pattern V → ℝ) (hw : ∀ I, 0 < w I)
    (h : Barrier D d u a) (hc : ColumnBound w (g-d) R)
    (he : (atomic V g u + D + R) * X = t • X) (ht : t < a) (hx : X * block 0 = X) :
    block 0 * X = X := by
  have hn := hc.total (fun I => (hw I).le) X
  have hh (I : Pattern V) (hi : I ≠ 0) :
      w I * (a-t+(g-d)*cost I) * vacNorm (block I * X) ≤
      w I * vacNorm (block I * (R * X)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.row hi he) (hw _).le
  have hb (I : Pattern V) (_ : I ∈ univ) :
      (g-d) * cost I * w I * vacNorm (block I * X) ≤
      w I * vacNorm (block I * (R * X)) := by
    by_cases hi : I = 0
    · subst I
      rw [cost_zero, mul_zero, zero_mul, zero_mul]
      exact mul_nonneg (hw _).le (vnorm_nn _)
    linarith [hh I hi, mul_nonneg (mul_nonneg (hw I).le (sub_nonneg.mpr ht.le))
      (vnorm_nn (block I * X))]
  have hz (I : Pattern V) (hi : I ≠ 0) : block I * X = 0 := by
    by_contra hne
    have hp := vnorm_pos (show block I * X * block 0 = block I * X by rw [mul_assoc,hx]) hne
    apply (not_lt.mpr hn)
    apply sum_lt_sum hb
    refine ⟨I, mem_univ I, ?_⟩
    linarith [hh I hi, mul_pos (mul_pos (hw I) (sub_pos.mpr ht)) hp]
  have hsum := Finset.sum_eq_single_of_mem (0 : Pattern V) (mem_univ _) (fun I _ hi => hz I hi)
  rwa [← Finset.sum_mul, block_sum, one_mul, eq_comm] at hsum

end Kondo
