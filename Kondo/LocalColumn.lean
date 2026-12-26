module

public import Kondo.Incidence

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {z r a b : ℝ} {C : Table V}

def fee (x : Tag) : ℝ := (if x = 1 then 1 else 0) + (if x = 2 then 3/4 else 0)

theorem fee_nn (x : Tag) : 0 ≤ fee x := by fin_cases x <;> norm_num [fee]

theorem fee_sum (I : Pattern V) : ∑ i, fee (I i) = cost I := by
  simp only [fee, sum_add_distrib,← Finset.sum_filter,sum_const,nsmul_eq_mul,
    cost,tCount,qCount,modes,one_mul,mul_comm]

def PerBond (w : Pattern V → ℝ) (o : V → ℕ) (J : V → V → ℝ) (C : Table V) (b : ℝ) : Prop :=
  ∀ i j, J i j ≠ 0 → ∀ I : Pattern V, ∀ A : Op V, block I * A = A →
    gaugeSum w (residual o (dressed C (bond o i j)) * A) ≤
      b * (fee (I i) + fee (I j)) * w I * vacNorm A

theorem perBond_column (hw : Factor w) (hs : ∀ i j, J i j = J j i)
    (hz : ∀ i, (∑ j, |J i j|) ≤ z) (hb : 0 ≤ b) (h : PerBond w o J C b) :
    ColumnBound w (z*b) (residual o (dressed C (kinetic o J))) := by
  intro I A ha
  let f (i : V) := b * fee (I i) * w I * vacNorm A
  have hf : ∀ i, 0 ≤ f i := fun i => mul_nonneg
    (mul_nonneg (mul_nonneg hb (fee_nn _)) (hw.nn _)) (vnorm_nn _)
  rw [residual_split o hs]
  have ht : z*b * cost I * w I * vacNorm A = z * ∑ i, f i := by
    simp only [f, ← Finset.sum_mul, ← Finset.mul_sum,fee_sum,mul_assoc]
  rw [ht]
  apply (gauge_sum hw.nn _ _).trans
  apply le_trans _ (edge_charge hs hz hf)
  refine sum_le_sum fun i _ => (gauge_sum hw.nn _ _).trans (sum_le_sum fun j _ => ?_)
  rw [gauge_scale]
  by_cases hij : J i j = 0
  · simp [hij]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  simpa only [f,mul_add,add_mul] using h i j hij I A ha

theorem quick_column (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w)
    (hs : ∀ i j, J i j = J j i) (hz : ∀ i, (∑ j, |J i j|) ≤ z) (hz0 : 0 ≤ z)
    (hr : 0 ≤ r) (hm : ∀ i, node w C i ≤ r)
    (ha : 0 ≤ a) (hx : ∀ i j, Control w (bond o i j) a) :
    ColumnBound w (z * (8/3 * ((1+r)^4 * a))) (residual o (dressed C (kinetic o J))) := by
  intro I A hA
  let M := 2*((1+r)^4 * a)
  have hM : 0 ≤ M := by unfold M; positivity
  rw [residual_split o hs]
  apply le_trans _ (show z * (active I).card * (M * (w I * vacNorm A)) ≤ _ from by
    have ht := mul_le_mul_of_nonneg_left (card_cost I)
      (mul_nonneg (mul_nonneg hz0 hM) (mul_nonneg (hw.nn I) (vnorm_nn A)))
    unfold M at *
    linarith)
  apply sum_scoped hw hs hz (active I) (mul_nonneg hM (mul_nonneg (hw.nn I) (vnorm_nn _)))
  · intro i j _
    have hc := control_dressed ho h hw hr hm (inside_bond ho i j).exterior (hx i j) ha
    simpa only [M, gauge_col w hA] using hc.res ho hw A
  · intro i j hi hj
    apply residual_miss ho h (inside_bond ho i j).exterior (gamma_bond o i j) _ hA
    simp_all only [mem_insert,mem_singleton,active_mem,not_not]
    rintro k (rfl | rfl) <;> assumption

end Kondo
