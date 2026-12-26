module

public import Kondo.RepCost
public import Kondo.RepFee

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Rep

open Kondo.Flow

open DOS Levels

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

theorem Region.point (h : Region J g u ℓ) (L : Levels (H o J g u))
    (hE : FreeModes J U e) (ho : Function.Injective o) (hj : ∀ i j, J i j = J j i)
    (hp : bipartite J η) (ht : 0 ≤ T) (ht' : T ≤ g/40) (i j : V) :
    let ω := L.equilibrium T
    |crossed ω i j + g*leading J η (fun y => zz ω y j) (g/20) i| ≤ 4/10^18*g := by
  let E : Levels (oneBody J) := ⟨U,e,hE.1,hE.2.1,hE.2.2⟩
  have hh := h.temp ht'
  have hg := h.pos
  have hb := zero_le_one.trans h.strip
  have hl := band_line L E 0 ho hj hp hg.le h.u0 ht hb hh.2
    (h.source U e ⟨hg.le,le_rfl⟩ (by positivity))
  have hd := L.direct E 0 ho hj hp (H_eom ho) (plus_H _ _ _ _) (pair_H ho hj hp g u)
    hg.le h.u0 ht h.mid.1 hh.1 hb hh.2 hl
  have he := hd.2.2 i j
  simp only [Nat.cast_ofNat] at he
  exact he.trans (h.cost_at hE hj hp ⟨hg.le,le_rfl⟩ i j)

theorem Region.mixed (h : Region J g u ℓ) (ho : Function.Injective o)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η)
    (ht : 0 < T) (ht' : T ≤ g/40) :
    let ω := gibbs (H o J g u) T false
    MixedControl ω o (0.094*g) ∧
    (∀ f, dirichlet (H o J g u) ω (M f) ≤ 0.094*g^2*∑ i, f i^2) ∧
    (∀ i j, |crossed ω i j + g*leading J η (fun y => zz ω y j) (g/20) i| ≤ 4/10^18*g) := by
  obtain ⟨L⟩ := Levels.exists_of_symm (H_trans o J g u hj)
  obtain ⟨U,e,hE⟩ := modes_exist J hj
  have hg := h.pos
  have hm := (h.test hE hj hp ht').control L ho hj hp hg.le h.u0 ht.le
  dsimp only
  rw [L.grand_eq ht]
  refine ⟨hm,fun f => ?_,h.point L hE ho hj hp ht.le ht'⟩
  exact (hm.slow (L.central T (plus_H _ _ _ _)) hg J u f).trans_eq (by ring)

end Rep

end Kondo
