module

public import Kondo.PathLaw
public import Kondo.Pointwise

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

/-- Correlations tested by any finite list of sites, with repetitions allowed. -/
def SpinForm {D : Type} (W : D → D → ℝ) : Prop :=
  (∀ i, W i i = 1/((4:ℕ):ℝ)) ∧ (∀ i j, W i j = W j i) ∧
  (∀ i j, |W i j| ≤ 1/((4:ℕ):ℝ)) ∧
  ∀ (I : Type) [Fintype I] (p : I → D) (f : I → ℝ),
    0 ≤ ∑ i, ∑ j, f i * f j * W (p i) (p j)

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ}
  {η : V → ℝ} {g u : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem State.spin_form (h : State ω) : SpinForm (zz ω) := by
  refine ⟨h.zz_self,?_,h.zz_abs,?_⟩
  · intro i j
    unfold zz
    rw [← h.2.1 (atSite i locZ * _),transpose_mul,lift_transpose,lift_transpose,z_trans]
  intro I _ p f
  have hh := h.2.2 (∑ i, f i • atSite (p i) locZ)
  simp only [Matrix.transpose_sum,transpose_smul,lift_transpose,z_trans,Finset.sum_mul] at hh
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,smul_eq_mul,
    ← mul_assoc] at hh
  exact hh.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (f j) (f i)]; rfl)

theorem FiniteLaw.moves (h : FiniteLaw (H o J g u) η) (ho : Function.Injective o)
    (hw : Ground (H o J g u) ω) (m : Motion J) (i j : V) :
    zz ω (m.site i) (m.site j) = zz ω i j := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,hu,_⟩,_⟩ := h
  have he := (hu _ (m.ground ho hw)).trans (hu _ hw).symm
  have hm : ω (m.act o (atSite i locZ * atSite j locZ)) = zz ω i j :=
    DFunLike.congr_fun he _
  rw [map_mul,m.on_site ho _ z_even,m.on_site ho _ z_even] at hm
  exact hm

variable {D : Type} {B : ℕ → Type} [∀ n, Fintype (B n)] {π : ∀ n, D → B n}
  {K : ∀ n, Op (B n)} {W : D → D → ℝ}

theorem SpinLimit.form (h : SpinLimit B π K W) : SpinForm W := by
  obtain ⟨ω,φ,hω,_,hl⟩ := h
  have hf (n : ℕ) := (hω (φ n)).1.1.spin_form
  refine ⟨fun i => tendsto_nhds_unique (hl i i)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((hf n).1 _).symm)),?_,?_,?_⟩
  · intro i j
    exact tendsto_nhds_unique (hl i j) ((hl j i).congr' (Eventually.of_forall
      fun n => (hf n).2.1 _ _))
  · intro i j
    exact le_of_tendsto ((hl i j).abs) (Eventually.of_forall fun n => (hf n).2.2.1 _ _)
  intro I _ p f
  have ht := tendsto_finsetSum (univ : Finset I) fun i _ =>
    tendsto_finsetSum (univ : Finset I) fun j _ => (hl (p i) (p j)).const_mul (f i * f j)
  exact ge_of_tendsto ht (Eventually.of_forall fun n =>
    (hf n).2.2.2 I (π (φ n) ∘ p) f)

theorem SpinLimit.shift (h : SpinLimit B π K W) (T : D → D)
    (he : ∀ n ρ, Ground (K n) ρ → ∀ i j,
      zz ρ (π n (T i)) (π n (T j)) = zz ρ (π n i) (π n j)) (i j : D) :
    W (T i) (T j) = W i j := by
  obtain ⟨ω,φ,hω,_,hl⟩ := h
  exact tendsto_nhds_unique ((hl (T i) (T j)).congr'
    (Eventually.of_forall fun n => he _ _ (hω (φ n)) i j)) (hl i j)

theorem SpinLimit.sign (h : SpinLimit B π K W) (s : D → ℝ)
    (he : ∀ n ρ, Ground (K n) ρ → ∀ i j,
      0 < s i * s j * zz ρ (π n i) (π n j)) (i j : D) :
    0 ≤ s i * s j * W i j := by
  obtain ⟨ω,φ,hω,_,hl⟩ := h
  exact ge_of_tendsto ((hl i j).const_mul (s i * s j))
    (Eventually.of_forall fun n => (he _ _ (hω (φ n)) i j).le)

end Kondo
