module

public import Kondo.SelfMap
public import Kondo.Difference

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {w : Pattern V → ℝ}
  {J : V → V → ℝ} {g u b : ℝ} {C D : Table V} {X Y Z : Op V}

def mass (w : Pattern V → ℝ) (C : Table V) :=
  ∑ I, cost I * w I * vacNorm (C I)

theorem mass_nn (hw : Factor w) (C : Table V) : 0 ≤ mass w C :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (cost_nn _) (hw.nn _)) (vnorm_nn _)

theorem mass_zero (ho : Function.Injective o) (h : Cluster o C) (hw : Factor w) :
    mass w C = 0 → C = 0 := by
  intro he
  funext I
  by_cases hi : I = 0
  · rw [hi,h.nil]; rfl
  have ht := (sum_eq_zero_iff_of_nonneg (s := univ)
    (f := fun I => cost I * w I * vacNorm (C I))
    (fun I _ => mul_nonneg (mul_nonneg (cost_nn _) (hw.nn _)) (vnorm_nn _))).mp he I (mem_univ _)
  have hp : 0 < cost I * w I := mul_pos (lt_of_lt_of_le (by norm_num) (cost_pos hi)) (hw.pos _)
  exact ((h.pure I).iff_col_zero ho).mp ((mul_eq_zero.mp ht).resolve_left hp.ne')

theorem drive_sub (o : V → ℕ) (g u : ℝ) (A B : Op V) :
    drive o g u A - drive o g u B = drive o g u (A-B) := by
  have ht (X Y : Op V) : create o (X-Y) = create o X - create o Y := by
    rw [sub_eq_add_neg,← neg_one_smul ℝ,create_add,create_smul,neg_one_smul,sub_eq_add_neg]
  funext I
  simp only [Pi.sub_apply,drive,piece,mul_sub,ht]
  split <;> simp [smul_sub]

theorem drive_le (o : V → ℕ) (hw : Factor w) (hg : 0 < g) (hu : 0 ≤ u) (X : Op V) :
    g * mass w (drive o g u X) ≤ gaugeSum w X := by
  rw [mass,Finset.mul_sum]
  exact sum_le_sum fun I _ => drive_cost _ hw hg hu I _

theorem comm_mass (hw : Factor w) (h : Cluster o C) (hc : ColumnBound w b (residual o X)) :
    gaugeSum w (comm X (totalC C)) ≤ b * mass w C := by
  rw [gauge_comm o w _ (show Exterior o ∅ (totalC C) from h.sum_out _)]
  exact hc.on_cluster hw h univ

theorem simpson_le (hw : Factor w) (hx : gaugeSum w X ≤ b)
    (hy : gaugeSum w Y ≤ b) (hz : gaugeSum w Z ≤ b) :
    gaugeSum w ((1/6:ℝ) • X + (2/3:ℝ) • Y + (1/6:ℝ) • Z) ≤ b := by
  apply (gauge_add hw.nn _ _).trans
  apply (add_le_add (gauge_add hw.nn _ _) le_rfl).trans
  rw [gauge_scale,gauge_scale,gauge_scale]
  norm_num
  linarith

theorem kt_contract (ho : Function.Injective o) (hw : Factor w) (hg : 0 < g) (hu : 0 ≤ u)
    (h : Cluster o C) (k : Cluster o D)
    (h₀ : ColumnBound w b (residual o (dressed C (kinetic o J))))
    (h₁ : ColumnBound w b (residual o (dressed (mid C D) (kinetic o J))))
    (h₂ : ColumnBound w b (residual o (dressed D (kinetic o J)))) :
    g * mass w (kt o J g u D - kt o J g u C) ≤ b * mass w (D-C) := by
  rw [kt,kt,drive_sub]
  apply (drive_le o hw hg hu _).trans
  rw [diff_kinetic ho h k J]
  exact simpson_le hw (comm_mass hw (k.sub h) h₀) (comm_mass hw (k.sub h) h₁)
    (comm_mass hw (k.sub h) h₂)

end Kondo
