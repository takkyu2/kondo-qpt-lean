module

public import Kondo.SeedCost

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


def seedBall (d : Tariff) (o : V → ℕ) (K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) : Set (Table V) :=
  {C | SymmetricTable o K η C ∧
    mass d.w (C - seed o K g u) ≤ (3/4)*Fintype.card V*d.r}

theorem SymmetricTable.sub (h : SymmetricTable o K η C) (k : SymmetricTable o K η D) :
    SymmetricTable o K η (C-D) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem mass_mid (v : d.Valid) (C D : Table V) :
    mass d.w (mid C D) ≤ (1/2)*mass d.w C + (1/2)*mass d.w D := by
  rw [mass,mass,mass,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  simp only [mid,Pi.add_apply,Pi.smul_apply]
  have he := mul_le_mul_of_nonneg_left
    (vnorm_add ((1/2:ℝ) • C I) ((1/2:ℝ) • D I)) (mul_nonneg (cost_nn I) (v.nonneg I))
  rw [vnorm_smul,vnorm_smul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at he
  linarith

theorem seed_mid (v : d.Valid) (hc : C ∈ seedBall d o K η g u)
    (hd : D ∈ seedBall d o K η g u) : mid C D ∈ seedBall d o K η g u := by
  refine ⟨(hc.1.smul _).add (hd.1.smul _),?_⟩
  have he (A : Table V) : mid C D - A = mid (C-A) (D-A) := by unfold mid; module
  rw [he]
  exact (mass_mid v _ _).trans (by linarith [hc.2,hd.2])

theorem seed_mem (v : d.Valid) (ho : Function.Injective o)
    (hs : ∀ i j, K i j = K j i) (hb : bipartite K η) (g u : ℝ) :
    seed o K g u ∈ seedBall d o K η g u := by
  refine ⟨seed_symmetric ho hs hb _ _,?_⟩
  rw [sub_self,show mass d.w (0 : Table V) = 0 by simp [mass]]
  exact mul_nonneg (by positivity) v.hr

theorem seed_closed (d : Tariff) (o : V → ℕ) (K : V → V → ℝ) (η : V → ℝ)
    (g u : ℝ) : IsClosed (seedBall d o K η g u) := by
  rw [seedBall,Set.ofPred_and]
  exact (closed_symmetric o K η).inter (isClosed_le
    ((cont_mass d.w).comp (continuous_id.sub continuous_const)) continuous_const)

theorem incident_add (v : d.Valid) (C D : Table V) (i : V) :
    incident d.w (C+D) i ≤ incident d.w C i + incident d.w D i := by
  rw [incident,incident,incident,← sum_add_distrib]
  apply sum_le_sum
  intro I _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (amount_add (v.factor _) _ _ _) (units_nn _)

omit [Fintype V] in
theorem isolate_charge (hb : bipartite K η) (i : V) : η i ≠ 0 := by
  intro he
  have hi := hb.1 i
  simp [he] at hi

variable [Nonempty M]

theorem Shell.seed_compact (G : Shell K next) (v : d.Valid)
    (ho : Function.Injective o) (hb : bipartite K η)
    (hz : (Fintype.card M:ℝ) = d.z) (hg : 3*d.z ≤ g) (hu : 0 ≤ u) :
    IsCompact (seedBall d o K η g u) := by
  have hp : 0 < g := by linarith [v.z_pos]
  apply compact_nodes ho (v.factor _) (seed_closed _ _ _ _ _ _) (fun C hC => hC.1.1)
    v.rad_nn
  intro C hC i
  have hh := hC.1.sub (seed_symmetric ho G.refl hb g u)
  have he := G.local_bound ho (x := d.x) (q := d.q) hh.2.1 hC.2 i
  apply (node_le (v.factor _) C i).trans
  have ht := incident_add v (C-seed o K g u) (seed o K g u) i
  rw [sub_add_cancel,G.seed_incident v ho hp hu,hz] at ht
  apply ht.trans
  change incident d.w _ _ ≤ d.r at he
  have hy := mul_le_mul_of_nonneg_left (v.seed_ratio hg hu) v.z_pos.le
  unfold Tariff.r at he
  linarith

end Kondo
