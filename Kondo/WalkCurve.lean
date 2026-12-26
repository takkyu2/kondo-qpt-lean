module

public import Kondo.WalkPhysical
public import Kondo.WalkLater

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

theorem compare (hg : 0 < g) (hl : g ≤ 1/2^22) (ha : 0 < a) (ht : a ≤ 1/256)
    (hε : 0 < ε) (hm : 1 < m) (hn : m ≤ n) :
    ∀ᶠ L : ℕ in atTop, ∀ ω, Ground (H (ordering _) (honeyJ L) g 0) ω →
      let K := freeK (honeyJ L) (g/20)
      value K*(corr (walk L) K honeyColor ω m - corr (walk L) K honeyColor ω n) ≤
        elapsed K honeyColor ω g a * remainder m + 2*penalty g a + a/32 + ε := by
  let t := (((n-m:ℕ):ℝ)+2)
  have hp : 0 < t := by unfold t; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (80000/g)
  filter_upwards [box_tests hg hl ha ht (div_pos (show 0 < 2*ε by positivity) hp) n,
    eventually_ge_atTop M,eventually_ge_atTop n] with L hs hL hLn ω hw
  have hv : 80000 ≤ ((L:ℝ)+3)*g := by
    rw [← div_le_iff₀ hg]
    linarith [show (M:ℝ) ≤ L by exact_mod_cast hL]
  have hu := curve hg hl ha ht (div_pos (show 0 < 2*ε by positivity) hp)
    hm hn hw hv (by omega) (hs ω hw)
  dsimp only at hu ⊢
  rw [mul_div_cancel₀ _ hp.ne'] at hu
  linarith only [hu]

end Diffusion

end Kondo
