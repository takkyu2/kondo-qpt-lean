module

public import Kondo.QuartCube
public import Kondo.RepOrder

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

open Kondo.Flow

/-- A nonempty interval of weak exchanges for every sufficiently small
fixed repulsion. The same constant bounds the scale throughout the region. -/
theorem cube_hubbard_scale (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1/2^144) :
    Real.sqrt u ≤ 1/2^72 ∧ ∀ g ∈ Set.Icc (Real.sqrt u) ((1:ℝ)/2^72),
      (∀ T : ℝ, 0 < T → T ≤ g^2/160 → 0.00012 ≤ cubeMagnetization g u T) ∧
      (∀ T : ℝ, 2^84*g^2 ≤ T → cubeMagnetization g u T = 0) ∧
      cubeTc g u ∈ Set.Icc (g^2/160) (2^84*g^2) := by
  have hs : Real.sqrt u ≤ 1/2^72 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,hu'.trans_eq (by norm_num)⟩
  refine ⟨hs,?_⟩
  rintro g ⟨hg,hl⟩
  have hp := (Real.sqrt_pos.mpr hu).trans_le hg
  have hu2 : u ≤ g^2 := (Real.sqrt_le_iff.mp hg).2
  have hw : Gas.Hub.Weak g u := ⟨hp,hl,hu.le,hu2⟩
  have ht : u ≤ g/8 := hu2.trans (by linarith only [mul_le_mul_of_nonneg_left hl hp.le,hp])
  have hm := (cube_hubbard_order g u hp hl hu.le ht).2.1
  have hh := fun (T : ℝ) (hT : 2^84*g^2 ≤ T) => Gas.Hub.upper hw hT
  have h : 0 < g^2/160 := by positivity
  exact ⟨hm,hh,ordered_boundary h (lt_of_lt_of_le (by norm_num) (hm _ h le_rfl)) hh⟩

end Kondo
