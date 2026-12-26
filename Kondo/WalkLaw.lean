module

public import Kondo.ReturnHoney
public import Kondo.HoneyMixed
public import Kondo.WaveHoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Diffusion

open Real Trinomial

variable {V : Type} [Fintype V] [DecidableEq V] {J K : V → V → ℝ} {η f v w : V → ℝ}
  {T B P X Y : Matrix V V ℝ} {o : V → ℕ} {ω : Op V →ₗ[ℝ] ℝ}
  {a g C D ε k e r s t c : ℝ} {n m L : ℕ} {i j : V}

structure Graph (J : V → V → ℝ) (η : V → ℝ) (T : Matrix V V ℝ) : Prop where
  sym : Tᵀ = T
  prob : T ∈ doublyStochastic ℝ V
  link : ∀ i j, (J i j)^2 = 3*T i j
  sign : ∀ i, η i*η i = 1
  alt : ∀ i j, J i j ≠ 0 → η i = -η j
  moves : ∀ i j, J i j ≠ 0 → 1 ≤ |J i j|
  row : ∀ i, ∑ j, |J i j| ≤ 3

theorem symmetric_prob (hs : Tᵀ = T) (hn : ∀ i j, 0 ≤ T i j)
    (hh : ∀ i, ∑ j, T i j = 1) : T ∈ doublyStochastic ℝ V := by
  exact mem_doublyStochastic_iff_sum.mpr ⟨hn,hh,fun j => by
    change ∑ i, (Tᵀ) j i = 1
    rw [hs,hh]⟩

theorem honey_graph (L : ℕ) : Graph (honeyJ L) honeyColor (walk L) := by
  have he (i j : Honey L) : (honeyJ L i j)^2 = 3*walk L i j := by
    rw [walk,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply]
    by_cases h : ∃ d, honeyStep i d = j
    · obtain ⟨d,rfl⟩ := h
      rw [honeyJ,bonds_at _ _ i (honey_inj i)]
      norm_num
    push Not at h
    simp [honeyJ,bonds,h]
  have hs : (walk L)ᵀ = walk L := by
    ext x y
    simp only [Matrix.transpose_apply,walk,Matrix.smul_apply,Matrix.of_apply,honey_symm y x]
  refine ⟨hs,symmetric_prob hs ?_ ?_,he,(honey_bip L).1,(honey_bip L).2,
    Growth.honey_one,fun i => (honey_abs i).le⟩
  · exact fun i j => by linarith only [he i j,sq_nonneg (honeyJ L i j)]
  intro i
  have ha := honey_sq i
  simp only [he,← Finset.mul_sum] at ha
  linarith only [ha]

theorem Graph.rev (h : Graph J η T) (i j : V) : T i j = T j i := by
  change (Tᵀ) j i = T j i
  rw [h.sym]

theorem Graph.rows (h : Graph J η T) (i : V) : ∑ j, T i j = 1 :=
  sum_row_of_mem_doublyStochastic h.prob i

theorem Graph.cols (h : Graph J η T) (i : V) : ∑ j, T j i = 1 :=
  sum_col_of_mem_doublyStochastic h.prob i

end Diffusion

end Kondo
