module

public import Kondo.WalkOuter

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

open Plane
variable {W : Site → Site → ℝ} {φ : ℕ → ℕ}
  {ρ : ∀ L, Op (Honey L) →ₗ[ℝ] ℝ} {b : ℝ}

theorem control (hg : 0 < g) (hl : g ≤ 1/2^22) :
    ∀ᶠ L : ℕ in atTop,
      let K := freeK (honeyJ L) (g/20)
      Regular K (value K) ∧ 0.0333 ≤ Infra.count K ∧ value K ≤ 0.338 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (80000/g)
  filter_upwards [eventually_ge_atTop M] with L hn
  have hv : 80000 ≤ ((L:ℝ)+3)*g := by
    rw [← div_le_iff₀ hg]
    linarith [show (M:ℝ) ≤ L by exact_mod_cast hn]
  have hx := (honey_dimer L g hg hl hv).2.1
  have hd : 0.0333 ≤ Infra.count (freeK (honeyJ L) (g/20)) :=
    (le_div_iff₀ (by positivity)).mpr hx
  have hK := regulate (honey_shell L) (by positivity : 0 < g/20) ((by norm_num : 0 < (0.0333:ℝ)).trans_le hd)
  have hu := (honey_frequencies L (g/20) (by positivity) (by linarith)
    (by linarith) (honeyOrigin L)).2.1
  refine ⟨hK,hd,?_⟩
  rw [← hK.row (honeyOrigin L)]
  exact (sum_congr rfl (fun j _ => hK.sym _ j)).le.trans hu

theorem large (hg : 0 < g) (hl : g ≤ 1/2^22) (ha : 0 < a) (ht : a ≤ 1/256)
    (hm : 1 < m) (hb : 0 ≤ b) (hε : 0 < ε) (hφ : StrictMono φ)
    (hρ : ∀ L, Ground (H (ordering _) (honeyJ L) g 0) (ρ L))
    (hw : ∀ i j, Tendsto (fun l => zz (ρ (φ l)) (honeyMod (φ l) i) (honeyMod (φ l) j))
      atTop (𝓝 (W i j))) (hd : Tendsto (fun j => honeySign origin*honeySign j*W origin j)
      cofinite (𝓝 b)) :
    ∀ᶠ l in atTop,
      let K := freeK (honeyJ (φ l)) (g/20)
      value K*(corr (walk (φ l)) K honeyColor (ρ (φ l)) m - b) ≤
        elapsed K honeyColor (ρ (φ l)) g a * remainder m + 2*penalty g a + a/32 + ε := by
  obtain ⟨n,hN,hc⟩ := ((eventual_end hg hl hb (half_pos hε) hφ hρ hw hd).and
    (eventually_ge_atTop m)).exists
  filter_upwards [hN,hφ.tendsto_atTop.eventually (control hg hl),
    hφ.tendsto_atTop.eventually (compare hg hl ha ht (half_pos hε) hm (by omega : m ≤ 2*n))]
    with l h1 h2 h3
  obtain ⟨hk,_,hu⟩ := h2
  have he := h3 _ (hρ _)
  dsimp only at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left h1 hk.pos.le,
    mul_le_mul_of_nonneg_right hu hε.le,hε]

end Diffusion

end Kondo
