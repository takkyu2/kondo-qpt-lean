module

public import Kondo.Norm

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {A B : Op V} {a b : ℝ}

structure Factor (w : Pattern V → ℝ) : Prop where
  pos : ∀ I, 0 < w I
  unit : w 0 = 1
  join : ∀ {I J}, Disjoint (active I) (active J) → w (overlay I J) = w I * w J

theorem Factor.nn (h : Factor w) (I : Pattern V) : 0 ≤ w I := (h.pos I).le

theorem Factor.flat (V : Type) [Fintype V] : Factor (1 : Pattern V → ℝ) :=
  ⟨fun _ => one_pos,rfl,fun _ => (one_mul (1:ℝ)).symm⟩

def Control (w : Pattern V → ℝ) (X : Op V) (k : ℝ) : Prop :=
  ∀ A, gaugeSum w (X * A) ≤ k * gaugeSum w A

theorem Control.one (w : Pattern V → ℝ) : Control w 1 1 := fun A => by simp

theorem Control.mono (hw : Factor w) (ha : Control w A a) (h : a ≤ b) :
    Control w A b :=
  fun X => (ha X).trans (mul_le_mul_of_nonneg_right h (gauge_nn hw.nn X))

theorem Control.compose (ha : Control w A a) (hb : Control w B b) (h : 0 ≤ a) :
    Control w (A * B) (a*b) := by
  intro X
  rw [mul_assoc,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb X) h)

theorem Control.smul (ha : Control w A a) (t : ℝ) : Control w (t • A) (|t| * a) := by
  intro X
  rw [smul_mul_assoc,gauge_scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha X) (abs_nonneg _)

theorem Control.neg (ha : Control w A a) : Control w (-A) a := by
  simpa using ha.smul (-1)

theorem Control.add (hw : Factor w) (ha : Control w A a) (hb : Control w B b) :
    Control w (A+B) (a+b) := by
  intro X
  rw [add_mul,add_mul]
  exact (gauge_add hw.nn _ _).trans (add_le_add (ha X) (hb X))

theorem Control.sub (hw : Factor w) (ha : Control w A a) (hb : Control w B b) :
    Control w (A-B) (a+b) := by
  rw [sub_eq_add_neg]
  exact ha.add hw hb.neg

theorem Control.sum (hw : Factor w) {D : Type} (s : Finset D)
    {f : D → Op V} {k : D → ℝ} (h : ∀ i ∈ s, Control w (f i) (k i)) :
    Control w (∑ i ∈ s, f i) (∑ i ∈ s, k i) := by
  intro X
  rw [Finset.sum_mul, Finset.sum_mul]
  exact (gauge_sum hw.nn _ _).trans (sum_le_sum fun i hi => h i hi X)

theorem Control.by_col (hw : Factor w)
    (h : ∀ (I : Pattern V) (X : Op V), block I * X = X →
      gaugeSum w (A * X) ≤ a * (w I * vacNorm X)) : Control w A a := by
  intro X
  have he : A * X = ∑ I, A * (block I * X) := by
    rw [← Finset.mul_sum, ← Finset.sum_mul, block_sum, one_mul]
  rw [he]
  apply (gauge_sum hw.nn _ _).trans
  unfold gaugeSum
  rw [Finset.mul_sum]
  exact sum_le_sum fun I _ => h I _ (by rw [← mul_assoc, block_sq])

theorem Pure.control (ho : Function.Injective o) (hw : Factor w) {I : Pattern V}
    (ha : Pure o I A) : Control w A (w I * vacNorm A) := by
  apply Control.by_col hw
  intro J X hx
  by_cases hd : Disjoint (active I) (active J)
  · rw [gauge_col _ (ha.on_block hx),ha.separate_norm ho hx hd,hw.join hd]
    exact (mul_mul_mul_comm _ _ _ _).le
  rw [disj_iff] at hd
  push Not at hd
  obtain ⟨i,hi,hj⟩ := hd
  have hh : A * X = 0 := by rw [← hx,← mul_assoc,ha.miss hi hj,zero_mul]
  rw [hh,gauge_zero]
  exact mul_nonneg (mul_nonneg (hw.nn _) (vnorm_nn _)) (mul_nonneg (hw.nn _) (vnorm_nn _))

@[simp] theorem gauge_one (hw : Factor w) : gaugeSum w 1 = 1 := by
  have ht : gaugeSum w 1 = gaugeSum w (block 0) := by
    unfold gaugeSum
    simp [vnorm_vac]
  rw [ht, gauge_col w (block_sq 0), hw.unit, one_mul]
  have he := vnorm_sq (block (0:Pattern V))
  rw [block_trans,block_sq,vacProject] at he
  nlinarith [vnorm_nn (block (0:Pattern V))]

theorem Control.vacuum (hw : Factor w) (ha : Control w A a) : gaugeSum w A ≤ a := by
  simpa [gauge_one hw] using ha 1

theorem control_create (ho : Function.Injective o) (hw : Factor w) (A : Op V) :
    Control w (create o A) (gaugeSum w A) := by
  rw [← sum_piece]
  apply Control.sum hw
  intro I _
  simpa only [piece_norm] using (piece_pure o ho I A).control ho hw

theorem Control.res (ho : Function.Injective o) (hw : Factor w) (ha : Control w A a) :
    Control w (residual o A) (2*a) := by
  rw [two_mul]
  exact ha.sub hw ((control_create ho hw A).mono hw (ha.vacuum hw))

end Kondo
