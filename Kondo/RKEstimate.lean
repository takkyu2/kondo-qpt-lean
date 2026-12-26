module

public import Kondo.QComparison

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem DOS.WeakBox.transfer (h : DOS.WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j)
    (hk : ∀ i, incidence K η i ≤ 1) (hm : ∀ i, moveCost J K (g/20) i ≤ 0.015*g*ℓ) :
    ExchangeControl o J K η g := by
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  have hr := h.rate hE hj hp hk hm
  refine exchange_control _ _ _ _ _ ho hj hp hc h.pos U e hE _ hr ?_
  refine (DOS.integralErr_end _ (Nat.cast_nonneg _) h.toSmall).trans_eq ?_
  rw [exchangeErrorScale,Nat.cast_ofNat,h.scale]
  ring

theorem DOS.WeakBox.exact (h : DOS.WeakBox J g ℓ)
    (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (hc : ∀ i j, Relation.ReflTransGen (fun a b => J a b ≠ 0) i j) :
    ExchangeControl o J (freeK J (g/20)) η g := by
  obtain ⟨h1,h2⟩ := h.matching hj hp
  exact h.transfer ho hj hp hc h1 h2

theorem honey_rkky (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22)
    (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    ExchangeControl (ordering _) (honeyJ L) (freeK (honeyJ L) (g/20)) honeyColor g := by
  exact (DOS.honey_weak L (DOS.small hg ht) hv).exact (ordering_injective _)
    honey_symm (honey_bip L) honey_connected

theorem cube_rkky (M : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    ExchangeControl (ordering _) (cubeJ M) (freeK (cubeJ M) (g/20)) cubeColor g := by
  exact (DOS.cube_weak M (DOS.small hg ht)).exact (ordering_injective _)
    cube_symm (cube_bip M) cube_connected

end Kondo
