module

public import Kondo.SpinTail

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology

namespace Kondo

/-- First take a common volume subsequence for every fixed pair of sites. -/
def SpinLimit {D : Type} (V : ℕ → Type) [∀ n, Fintype (V n)]
    (π : ∀ n, D → V n) (K : ∀ n, Op (V n)) (W : D → D → ℝ) : Prop :=
  ∃ (ω : ∀ n, Op (V n) →ₗ[ℝ] ℝ) (φ : ℕ → ℕ),
    (∀ n, Ground (K n) (ω n)) ∧ StrictMono φ ∧
    ∀ i j, Tendsto (fun n => zz (ω (φ n)) (π (φ n) i) (π (φ n) j)) atTop (𝓝 (W i j))

def SpinDecay {D : Type} (V : ℕ → Type) [∀ n, Fintype (V n)]
    (π : ∀ n, D → V n) (K : ∀ n, Op (V n)) (B : ℝ) : Prop :=
  (∃ W, SpinLimit V π K W) ∧ ∀ W, SpinLimit V π K W → ∀ i,
    Summable (fun j => W i j ^ 2) ∧ (∑' j, W i j ^ 2) ≤ B ∧
    Tendsto (W i) cofinite (𝓝 0)

variable {D : Type} {V : ℕ → Type} [∀ n, Fintype (V n)] {π : ∀ n, D → V n}
  {K : ∀ n, Op (V n)} {W : D → D → ℝ} {B : ℝ}

theorem spin_limit_exists [Countable D] (π : ∀ n, D → V n) (K : ∀ n, Op (V n)) :
    ∃ W, SpinLimit V π K W := by
  choose ω hω using fun n => ground_exists (K n)
  let x (n : ℕ) (i j : D) := zz (ω n) (π n i) (π n j)
  have hc : IsCompact (Set.Icc (fun _ _ : D => (-1/4:ℝ)) (fun _ _ : D => (1/4:ℝ))) :=
    isCompact_Icc
  have hp (n : ℕ) : x n ∈ Set.Icc (fun _ _ : D => (-1/4:ℝ)) (fun _ _ : D => (1/4:ℝ)) := by
    have hh (i j : D) : -(1/4) ≤ x n i j ∧ x n i j ≤ 1/4 :=
      abs_le.mp ((hω n).1.1.zz_abs _ _)
    exact ⟨fun i j => by simpa only [neg_div] using (hh i j).1,fun i j => (hh i j).2⟩
  obtain ⟨Y,_,φ,hφ,hY⟩ := hc.tendsto_subseq hp
  exact ⟨Y,ω,φ,hω,hφ,fun i j => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hY i) j⟩

omit [∀ n, Fintype (V n)] in
theorem eventually_injective (h : ∀ i j, i ≠ j → ∀ᶠ n in atTop, π n i ≠ π n j)
    (s : Finset D) : ∀ᶠ n in atTop, Set.InjOn (π n) (s : Set D) := by
  have ht : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ j ∈ s, π n i = π n j → i = j := by
    apply s.eventually_all.mpr
    intro i _
    apply s.eventually_all.mpr
    intro j _
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    exact (h i j he).mono fun _ hk hf => (hk hf).elim
  exact ht.mono fun _ hn _ hi _ hj => hn _ hi _ hj

theorem limit_row (hinj : ∀ i j, i ≠ j → ∀ᶠ n in atTop, π n i ≠ π n j)
    (h : ∀ n ω, Ground (K n) ω → ∀ i, ∑ j, zz ω i j ^ 2 ≤ B)
    (hW : SpinLimit V π K W) (i : D) (s : Finset D) : ∑ j ∈ s, W i j ^ 2 ≤ B := by
  obtain ⟨ω,φ,hω,hφ,hl⟩ := hW
  have ht := tendsto_finsetSum s fun j _ => (hl i j).pow 2
  apply le_of_tendsto ht
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_injective hinj s)] with n hn
  apply le_trans _ (h (φ n) _ (hω _) (π (φ n) i))
  exact sum_le_sum_of_injOn (π (φ n)) hn (subset_univ _) (fun _ _ => le_rfl)
    (fun _ _ _ => sq_nonneg _)

theorem decay_of_gap [Countable D] (π : ∀ n, D → V n) (K : ∀ n, Op (V n))
    (hinj : ∀ i j, i ≠ j → ∀ᶠ n in atTop, π n i ≠ π n j)
    (h : ∀ n ω, Ground (K n) ω → ∀ i, ∑ j, zz ω i j ^ 2 ≤ B) :
    SpinDecay V π K B := by
  refine ⟨spin_limit_exists π K,?_⟩
  intro Y hY i
  have hr := limit_row hinj h hY i
  have hs := summable_of_sum_le (fun _ => sq_nonneg _) hr
  refine ⟨hs,hs.tsum_le_of_sum_le hr,?_⟩
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto _).comp hs.tendsto_cofinite_zero

end Kondo
