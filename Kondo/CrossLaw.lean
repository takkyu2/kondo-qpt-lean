module

public import Kondo.MixedLaw

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {g ℓ s : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

open Levels DOS

variable {T R : ℝ} {ω : Op V →ₗ[ℝ] ℝ}

theorem honey_response (L : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22)
    (hv : 80000 ≤ ((L:ℝ)+3)*g) :
    MixedBox (ordering _) (honeyJ L) honeyColor g 0.085 5.83 := by
  have h := DOS.small hg ht
  exact (DOS.honey_weak L h hv).mixed_box (R := 0.338) (z := 3) (r := 7)
    (ordering_injective _) honey_symm (honey_bip L) honey_connected honey_zero
    (by norm_num) (fun i => (honey_abs i).le) (by linarith)
    (fun i => (honey_frequencies L _ h.mid.1 h.mid.2 (by linarith) i).2.1)
    (by norm_num) (by norm_num) Slab.honey_fee

theorem cube_response (M : ℕ) (g : ℝ) (hg : 0 < g) (ht : g ≤ 1/2^22) :
    MixedBox (ordering _) (cubeJ M) cubeColor g 0.094 11.6 := by
  have h := DOS.cube_weak M (DOS.small hg ht)
  exact h.mixed_box (R := 0.372) (z := 6) (r := 13)
    (ordering_injective _) cube_symm (cube_bip M) cube_connected cube_zero
    (by norm_num) (fun i => (cube_abs i).le) (by linarith)
    h.ker (by norm_num) (by norm_num) Slab.cube_fee

end Kondo
