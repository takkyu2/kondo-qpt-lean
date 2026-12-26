module

public import Kondo.Mass

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {s : Set (Table V)} {C : Table V} {I : Pattern V} {A : Op V}

theorem entry_sq (A : Op V) (x y : Config V) :
    (A x y)^2 ≤ (Aᵀ * A) y y := by
  rw [Matrix.mul_apply,sq]
  exact single_le_sum (f := fun k => A k y * A k y)
    (fun k _ => mul_self_nonneg (A k y)) (mem_univ x)

theorem empty_le (s : Finset V) (y : Config V) : emptyAt s y y ≤ 1 := by
  have ht := entry_sq (emptyAt s) y y
  rw [emptyAt_trans,emptyAt_sq] at ht
  nlinarith

theorem Pure.entry (ho : Function.Injective o) (ha : Pure o I A) (x y : Config V) :
    |A x y| ≤ vacNorm A := by
  apply le_of_sq_le_sq _ (vnorm_nn A)
  rw [sq_abs]
  apply (entry_sq A x y).trans
  rw [ha.isometry ho,Matrix.smul_apply,smul_eq_mul]
  exact mul_le_of_le_one_right (sq_nonneg _) (empty_le _ _)

open scoped Matrix.Norms.Elementwise in
theorem compact_table (ho : Function.Injective o) (hs : IsClosed s)
    (hc : ∀ C ∈ s, Cluster o C) {bound : Pattern V → ℝ} (hb : ∀ I, 0 ≤ bound I)
    (ht : ∀ C ∈ s, ∀ I, vacNorm (C I) ≤ bound I) : IsCompact s := by
  have hp : IsCompact {C : Table V | ∀ I, C I ∈ Metric.closedBall (0:Op V) (bound I)} :=
    isCompact_pi_infinite (fun I => isCompact_closedBall _ (bound I))
  apply hp.of_isClosed_subset hs
  intro C hC I
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff (hb I)]
  intro x y
  rw [Real.norm_eq_abs]
  exact (((hc C hC).pure I).entry ho x y).trans (ht C hC I)

theorem bound_node (h : Cluster o C) (hw : Factor w) {r : ℝ} (hr : 0 ≤ r)
    (hp : ∀ i, node w C i ≤ r) (I : Pattern V) : vacNorm (C I) ≤ r / w I := by
  rw [le_div_iff₀ (hw.pos I),mul_comm]
  by_cases hi : I = 0
  · rw [hi,h.nil,vnorm_zero,mul_zero]; exact hr
  obtain ⟨i,hI⟩ := Function.ne_iff.mp hi
  apply le_trans _ (hp i)
  exact single_le_sum (f := fun J => w J * vacNorm (C J))
    (fun _ _ => mul_nonneg (hw.nn _) (vnorm_nn _)) (mem_filter.mpr ⟨mem_univ _,hI⟩)

theorem compact_nodes (ho : Function.Injective o) (hw : Factor w) (hs : IsClosed s)
    (hc : ∀ C ∈ s, Cluster o C) {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ C ∈ s, ∀ i, node w C i ≤ r) : IsCompact s :=
  compact_table ho hs hc (bound := fun I => r / w I) (fun _ => div_nonneg hr (hw.nn _))
    fun C hC => bound_node (hc C hC) hw hr (ht C hC)

end Kondo
