module

public import Kondo.SeedBall
public import Kondo.Retention

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I J : Pattern V}
  {A B F X Y : Op V} {s r a b c l n t : ℝ} {d : Tariff}
  {C D E : Table V} {η : V → ℝ}

variable {K : V → V → ℝ} {g u : ℝ} {M : Type} [Fintype M] {next : V → M → V}


structure Setting (d : Tariff) (o : V → ℕ) (K : V → V → ℝ)
    (next : V → M → V) (η : V → ℝ) (g u : ℝ) : Prop where
  graph : Shell K next
  valid : d.Valid
  inj : Function.Injective o
  degree : (Fintype.card M:ℝ) = d.z
  colors : bipartite K η
  strong : 3*d.z ≤ g
  rep : 0 ≤ u

structure Partitioned (d : Tariff) (K : V → V → ℝ) (C D : Table V) (s : ℝ) : Prop where
  band : d.Band s
  localBound : ∀ i, incident d.w D i ≤ d.r
  share : ∀ i j, K i j ≠ 0 → shared d.w D i j = d.m-s
  alone : ∀ i j, K i j ≠ 0 → singleEnd d.w D i j ≤ s-d.b
  win : ∀ i j, K i j ≠ 0 → Window d s C i j

namespace Setting

variable (H : Setting d o K next η g u)
include H

omit [Fintype V] in
theorem positive : 0 < g := by linarith [H.valid.z_pos,H.strong]

omit [Fintype V] in
theorem sign (i : V) : η i ≠ 0 := isolate_charge H.colors i

theorem seed_sym : SymmetricTable o K η (seed o K g u) :=
  seed_symmetric H.inj H.graph.refl H.colors g u

theorem tail_sym (hc : C ∈ seedBall d o K η g u) :
    SymmetricTable o K η (C-seed o K g u) := hc.1.sub H.seed_sym

variable [Nonempty M]

theorem split (hc : C ∈ seedBall d o K η g u) (i : V) :
    ∃ s, Partitioned d K C (C-seed o K g u) s := by
  let D := C - seed o K g u
  have hd : SymmetricTable o K η D := H.tail_sym hc
  have hf := H.valid.factor V
  obtain ⟨a⟩ : Nonempty M := inferInstance
  let s := d.m - shared d.w D i (next i a)
  have hl (j : V) : incident d.w D j ≤ d.r :=
    H.graph.local_bound H.inj hd.2.1 hc.2 j
  have ha : d.Band s := by
    refine ⟨H.valid,?_,sub_le_self _ (shared_nn hf D _ _)⟩
    have he := hl i
    rw [Tariff.Valid.r_eq d] at he
    unfold s
    linarith [shared_split d.w D i (next i a),single_nn hf D i (next i a)]
  have hk (k l : V) (h : K k l ≠ 0) : shared d.w D k l = d.m-s := by
    have he : shared d.w D k l = shared d.w D i (next i a) :=
      H.graph.edge_const H.inj hd.2.1 h (H.graph.adj i a)
    rw [he]
    unfold s
    ring
  have hs (k l : V) (h : K k l ≠ 0) : singleEnd d.w D k l ≤ s-d.b := by
    have he := hl k
    rw [Tariff.Valid.r_eq d] at he
    linarith [shared_split d.w D k l,hk k l h]
  have hu (k l : V) (h : K k l ≠ 0) : singleEnd d.w C k l ≤ s := by
    have ht := single_add H.valid D (seed o K g u) k l
    rw [show D + seed o K g u = C by unfold D; abel] at ht
    linarith [hs k l h,H.graph.seed_one H.valid H.inj H.degree H.strong H.rep h]
  have hp (k l : V) (h : K k l ≠ 0) : shared d.w C k l ≤ d.rad-s := by
    have ht := shared_add H.valid D (seed o K g u) k l
    rw [show D + seed o K g u = C by unfold D; abel,
      H.graph.seed_shared H.valid H.inj h H.positive H.rep,hk k l h,Tariff.m] at ht
    linarith [H.valid.seed_ratio H.strong H.rep]
  refine ⟨s,ha,hl,hk,hs,?_⟩
  intro k l h
  have hr : K l k ≠ 0 := by rw [H.graph.refl l k]; exact h
  exact ⟨H.graph.edge_ne h,ha,hu k l h,hu l k hr,hp k l h,hp l k hr⟩

theorem quotient (hc : C ∈ seedBall d o K η g u) :
    ColumnBound d.w (d.z*(59/20)) (residual o (dressed C (kinetic o K))) := by
  apply perBond_column (H.valid.factor _) H.graph.refl
    (fun i => by rw [H.graph.degree,H.degree]) (by norm_num)
  intro i j h I X hx
  obtain ⟨s,p⟩ := H.split hc i
  rw [mul_assoc _ (d.w I)]
  exact (p.win i j h).column H.inj hc.1 H.sign hx

end Setting

end Kondo
