module

public import Kondo.CubeQ
public import Kondo.UnifSpin

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

open Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K : V → V → ℝ} {η : V → ℝ}
  {A B : Op V} {g u a b : ℝ}

theorem cube_frequencies (m : ℕ) (s : ℝ) (hs : 0 < s) (x : Cube m) :
    qSq (cubeJ m) x s ≤ 4/3 ∧ kernelNorm (cubeJ m) s x ≤ 7/6 := by
  exact ⟨DOS.cube_q x hs,(DOS.cube_free_size m hs x).2⟩

theorem cube_time (m : ℕ) (g a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (ha : 0 < a) (hx : a ≤ 1/512)
    (ω : Op (Cube m) →ₗ[ℝ] ℝ) (hw : Ground (H (ordering _) (cubeJ m) g 0) ω) :
    TimeBound (ordering _) (cubeJ m) ω g a (49/6) 4370 := by
  exact ground_time (ordering (Cube m)) (cubeJ m) cubeColor g a (7/6) (49/6) 4370
    (ordering_injective _) cube_symm (cube_bip m) cube_zero (fun i => (cube_abs i).le)
    hg hg' ha hx (by norm_num) (by norm_num) (by norm_num)
    (DOS.cube_free_size m hg) cube_connected ω hw

theorem cube_grand_time (m : ℕ) (g T a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (ht : 0 < T) (htd : T ≤ g/2) (ha : 0 < a) (hx : a ≤ 1/512) :
    TimeBound (ordering _) (cubeJ m) (gibbs (H (ordering _) (cubeJ m) g 0) T false)
      g a (49/6) 4370 := by
  exact grand_time (ordering (Cube m)) (cubeJ m) cubeColor g a (7/6) (49/6) 4370
    (ordering_injective _) cube_symm (cube_bip m) cube_zero (fun i => (cube_abs i).le)
    hg hg' ha hx (by norm_num) (by norm_num) (by norm_num)
    (DOS.cube_free_size m hg) T ht htd

theorem honey_grand_time (L : ℕ) (g T a : ℝ) (hg : 0 < g) (hg' : g ≤ 1)
    (hv : 1 ≤ ((L:ℝ)+3)*g) (ht : 0 < T) (htd : T ≤ g/2)
    (ha : 0 < a) (hx : a ≤ 1/512) :
    TimeBound (ordering _) (honeyJ L) (gibbs (H (ordering _) (honeyJ L) g 0) T false)
      g a 1260 605250 := by
  exact grand_time (ordering (Honey L)) (honeyJ L) honeyColor g a 180 1260 605250
    (ordering_injective _) honey_symm (honey_bip L) honey_zero
    (fun i => (honey_abs i).trans_le (by norm_num)) hg hg' ha hx
    (by norm_num) (by norm_num) (by norm_num) (DOS.honey_free_size L hg hv) T ht htd

end Kondo
