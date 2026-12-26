module

public import Kondo.RouteBlock
public import Kondo.RouteFraction

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

theorem cube_exchange_window (d : ℝ) (hd : 0 < d) (hu : d ≤ 1/10^15) :
    ∀ᶠ m : ℕ in Filter.atTop, let K := freeK (cubeJ m) d 0
    let A := ∑ i, K i
    0.113805 ≤ A ∧ A ≤ 0.11384 ∧ 0.054012 ≤ K 0 ∧ K 0 ≤ 0.054037 ∧
    0.059768 ≤ A-K 0 ∧ A-K 0 ≤ 0.059828 ∧ (∀ a, 0.008045526 ≤ K (delta a)) ∧
    ∃ B : Finset (Cube m), B.card = 1024 ∧ 0 ∉ B ∧
      (∀ x ∈ B, ∀ a, ∃ z : ℤ, |z| ≤ 8 ∧ (z : Period m) = x a) ∧
      0.059105652 ≤ ∑ i ∈ B, K i := by
  filter_upwards [CWalk.large hd hu] with m hm
  have hb : 8 ≤ m := by have := hm.box; omega
  exact ⟨hm.mass.1,hm.mass.2,hm.diagonal.1,hm.diagonal.2,hm.off.1,hm.off.2,
    fun a => Routes.adjacent hm a.1 a.2,Routes.block m,Routes.block_card hb,
    Routes.block_zero hb,Routes.block_size m,Routes.block_kernel hm⟩

end Kondo
