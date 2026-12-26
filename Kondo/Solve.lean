module

public import Kondo.SmallBox
public import Kondo.Topology

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {s : Set (Table V)} {g u b d r : ℝ} {C D : Table V}

/-- Compactness gives a minimizer of the defect. One iteration strictly
improves any positive minimum by the exact three-point difference identity. -/
theorem solve (ho : Function.Injective o) (hw : Factor w) (hg : 0 < g) (hu : 0 ≤ u)
    (hb : b < g) (hs : IsCompact s) (hne : s.Nonempty)
    (hc : ∀ C ∈ s, Cluster o C) (hm : ∀ C ∈ s, ∀ D ∈ s, mid C D ∈ s)
    (ht : ∀ C ∈ s, kt o J g u C ∈ s ∧
      ColumnBound w b (residual o (dressed C (kinetic o J)))) :
    ∃ C ∈ s, kt o J g u C = C := by
  let F := kt o J g u
  have hf : Continuous (fun C => mass w (F C - C)) :=
    (cont_mass w).comp ((cont_kt _ _ _ _).sub continuous_id)
  obtain ⟨C,hC,hmin⟩ := hs.exists_isMinOn hne hf.continuousOn
  have hD : F C ∈ s := (ht C hC).1
  have hp : mass w (F C - C) ≤ mass w (F (F C) - F C) := hmin hD
  have he : g * mass w (F (F C) - F C) ≤ b * mass w (F C - C) :=
    kt_contract ho hw hg hu (hc C hC) (hc _ hD) (ht _ hC).2 (ht _ (hm C hC _ hD)).2 (ht _ hD).2
  have hn := mass_nn hw (F C - C)
  have hz : mass w (F C - C) = 0 := by
    apply le_antisymm _ hn
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    linarith [mul_le_mul_of_nonneg_left hp hg.le]
  exact ⟨C,hC,sub_eq_zero.mp (mass_zero ho ((hc _ hD).sub (hc C hC)) hw hz)⟩

theorem solve_gap (ho : Function.Injective o) (hw : Factor w) (hg : 0 < g) (hu : 0 ≤ u)
    (hs : ∀ i j, J i j = J j i)
    (hb : b < g) (hp : IsCompact s) (hne : s.Nonempty)
    (hc : ∀ C ∈ s, Good o C) (hm : ∀ C ∈ s, ∀ D ∈ s, mid C D ∈ s)
    (ht : ∀ C ∈ s, kt o J g u C ∈ s ∧
      ColumnBound w b (residual o (dressed C (kinetic o J)))) :
    Insulator (H o J g u) (g-b) u := by
  obtain ⟨C,hC,hf⟩ := solve ho hw hg hu hb hp hne (fun A hA => (hc A hA).toCluster) hm ht
  apply kt_gap ho hs hg hu (sub_pos.mpr hb) hw.pos (hc C hC).toCluster (hc C hC).intern hf
  rw [sub_sub_cancel]
  exact (ht C hC).2

theorem compact_patch (ho : Function.Injective o) (hw : Factor w) (hr : 0 ≤ r) :
    IsCompact (patch w o r) := by
  apply compact_nodes ho hw (closed_patch _ _ _) (fun C hC => hC.1.toCluster)
    (r := 4/3*r) (by positivity)
  exact fun C hC i => (node_cost hw C i).trans (by gcongr; exact hC.2 i)

theorem patch_mid (hw : Factor w) (h : C ∈ patch w o r) (k : D ∈ patch w o r) :
    mid C D ∈ patch w o r := by
  refine ⟨(h.1.smul _).add (k.1.smul _),?_⟩
  intro i
  apply le_trans _ (show (1/2:ℝ)*rootMass w C i + (1/2:ℝ)*rootMass w D i ≤ r
    by linarith [h.2 i,k.2 i])
  rw [rootMass,rootMass,rootMass,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun I _ => ?_
  simp only [mid,Pi.add_apply,Pi.smul_apply]
  have ht := mul_le_mul_of_nonneg_left
    (vnorm_add ((1/2:ℝ) • C I) ((1/2:ℝ) • D I)) (mul_nonneg (cost_nn I) (hw.nn I))
  rw [vnorm_smul,vnorm_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at ht
  linarith

theorem patch_zero (w : Pattern V → ℝ) (o : V → ℕ) (hr : 0 ≤ r) : 0 ∈ patch w o r :=
  ⟨Good.zero o,fun i => by simpa [rootMass,vnorm_zero] using hr⟩

end Kondo
