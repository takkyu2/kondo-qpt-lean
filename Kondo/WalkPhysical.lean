module

public import Kondo.WalkEstimate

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

theorem curve (hg : 0 < g) (hl : g ≤ 1/2^22) (ha : 0 < a) (ht : a ≤ 1/256)
    (hε : 0 < ε) (hm : 1 < m) (hn : m ≤ n)
    {ω : Op (Honey L) →ₗ[ℝ] ℝ} (hw : Ground (H (ordering _) (honeyJ L) g 0) ω)
    (hv : 80000 ≤ ((L:ℝ)+3)*g) (hk : n < L+3)
    (hs : ∀ l ≤ n, Slab.localMixed (ordering _) (honeyJ L) honeyColor
      (H (ordering _) (honeyJ L) g 0) a (size l) ((g*ε)^2) ω) :
    let K := freeK (honeyJ L) (g/20)
    value K*(corr (walk L) K honeyColor ω m - corr (walk L) K honeyColor ω n) ≤
      elapsed K honeyColor ω g a * remainder m + (((n-m:ℕ):ℝ)+2)*ε/2 + 2*penalty g a + a/32 := by
  let K := freeK (honeyJ L) (g/20)
  have hf := honey_finite L g 0 hg le_rfl
  have hi := ground_rotation (ordering_injective _) honey_symm (honey_bip L)
    honey_connected hg le_rfl hw
  have hu := (honey_response L g hg hl hv).1 _ hw
  have hD := (honey_dimer L g hg hl hv).2.1
  have hd : 0 < Infra.count K := div_pos (lt_of_lt_of_le (by positivity) hD) (by positivity)
  exact estimate (honey_graph L) (honey_shell L) hg ha ht (ordering_injective _)
    hf hw hi hu hd hε hm hn (fun i hit => honey_return (hit.trans_lt hk)) hs

end Diffusion

end Kondo
