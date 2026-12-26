module

public import Kondo.Incident
public import Kondo.Response

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {z r a b g u : ℝ} {C : Table V}

theorem drive_cost (o : V → ℕ) (hw : Factor w) (hg : 0 < g) (hu : 0 ≤ u)
    (I : Pattern V) (X : Op V) :
    g * (cost I * w I * vacNorm (drive o g u X I)) ≤ w I * vacNorm (block I * X) := by
  by_cases hi : I = 0
  · rw [hi,cost_zero,zero_mul,zero_mul,mul_zero]
    exact mul_nonneg (hw.nn _) (vnorm_nn _)
  have ht := level_pos hg hu hi
  calc
    _ ≤ level I g u * (w I * vacNorm (drive o g u X I)) := by
      rw [← mul_assoc g]
      have hh : g * cost I ≤ level I g u := le_add_of_nonneg_right (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh
        (mul_nonneg (hw.nn _) (vnorm_nn (drive o g u X I)))
    _ = _ := by
      rw [drive,ite_eq_right hi,vnorm_smul,abs_neg,abs_of_pos (inv_pos.mpr ht),piece_norm]
      field_simp

theorem gauge_root (w : Pattern V → ℝ) (X : Op V) (i : V) :
    gaugeSum w (comm X (P i)) = ∑ I ∈ hits i univ, w I * vacNorm (block I * X) := by
  rw [gaugeSum,hits,Finset.sum_filter]
  refine sum_congr rfl fun I _ => ?_
  have he : block I * comm X (P i) * block 0 =
      if I i ≠ 0 then block I * X * block 0 else 0 := by
    rw [comm,mul_sub,sub_mul,← mul_assoc,← mul_assoc (block I) (P i),right_P,
      mul_assoc _ (P i),P_block]
    by_cases hi : I i = 0 <;> simp [hi]
  rw [← vnorm_vac,he]
  split <;> simp [vnorm_vac,vnorm_zero]

theorem root_response (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w)
    (hg : 0 < g) (hu : 0 ≤ u) (X : Op V) (i : V)
    (hc : ColumnBound w b (residual o (dressed C X))) :
    g * rootMass w (drive o g u (dressed C X)) i ≤
      gaugeSum w (dressed C (comm X (P i))) + b * rootMass w C i := by
  calc
    _ ≤ gaugeSum w (comm (dressed C X) (P i)) := by
      rw [gauge_root,rootMass, Finset.mul_sum]
      exact sum_le_sum fun I _ => drive_cost o hw hg hu I _
    _ ≤ _ := by
      rw [root_identity ho h]
      apply (gauge_add hw.nn _ _).trans
      apply add_le_add le_rfl
      rw [gauge_comm o w _ (show Exterior o ∅ (rooted C i) from h.sum_out _)]
      exact hc.on_cluster hw h _

theorem ColumnBound.mono (hw : Factor w) {X : Op V} (h : ColumnBound w a X) (hab : a ≤ b) :
    ColumnBound w b X := by
  intro I A ha
  apply (h I _ ha).trans
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab (cost_nn I)) (hw.nn I))
    (vnorm_nn _)

def patch (w : Pattern V → ℝ) (o : V → ℕ) (r : ℝ) : Set (Table V) :=
  {C | Good o C ∧ ∀ i, rootMass w C i ≤ r}

theorem coarse_patch (ho : Function.Injective o) (hs : ∀ i j, J i j = J j i)
    (hz : ∀ i, (∑ j, |J i j|) ≤ z) (hz0 : 0 ≤ z)
    (hg : 0 < g) (hu : 0 ≤ u) (hbig : 155*z ≤ g) (h : C ∈ patch 1 o (3/20)) :
    kt o J g u C ∈ patch 1 o (3/20) ∧
      ColumnBound 1 (45*z) (residual o (dressed C (kinetic o J))) := by
  have hw := Factor.flat V
  have hc := h.1.toCluster
  have hm (i : V) : node 1 C i ≤ 1/5 :=
    (node_cost hw C i).trans (by linarith [h.2 i])
  have hb := quick_column ho hc hw hs hz hz0 (by norm_num : (0:ℝ) ≤ 1/5) hm
    (by norm_num : (0:ℝ) ≤ 8) (control_bond ho)
  refine ⟨⟨h.1.map ho hs,?_⟩,hb.mono hw (by linarith)⟩
  intro i
  have hd := dressed_incident ho hc hw hs hz (by norm_num : (0:ℝ) ≤ 1/5) hm
    (by norm_num : (0:ℝ) ≤ 8) (control_bond ho) i
  have ht := root_response ho hc hw hg hu (kinetic o J) i hb
  apply le_of_mul_le_mul_left _ hg
  unfold kt
  linarith [mul_le_mul_of_nonneg_left (h.2 i) hz0]

end Kondo
