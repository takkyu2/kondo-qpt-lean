module

public import Kondo.CubicSmall
public import Kondo.TightLeg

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

/-- Constants for the finite volume estimates. The upper bound on u is
relative to the target coupling, not the running interpolation parameter. -/
structure Region (J : V → V → ℝ) (g u ℓ : ℝ) : Prop extends DOS.WeakBox J g ℓ where
  small_g : g ≤ 1/2^72
  u0 : 0 ≤ u
  u8 : u ≤ g/8

theorem cube (m : ℕ) (hg : 0 < g) (hl : g ≤ 1/2^72) (hu : 0 ≤ u) (hu' : u ≤ g/8) :
    Region (cubeJ m) g u (Real.log (20/g)) :=
  ⟨cube_weak m (small hg (hl.trans (by norm_num))),hl,hu,hu'⟩

open Real

theorem tiny (hg : 0 < g) (hl : g ≤ 1/2^72) :
    g*(log (20/g))^2 ≤ 7/10^19 := by
  have hh : 2 ≤ log (20/(1/2^72)) ∧ log (20/(1/2^72)) ≤ 54 := by
    rw [show (20:ℝ)/(1/2^72) = 5/4 * 2^76 by norm_num,log_mul (by norm_num) (by norm_num),
      Real.log_pow,Nat.cast_ofNat]
    constructor
    · linarith [log_two_gt_d9,log_nonneg (by norm_num : (1:ℝ) ≤ 5/4)]
    linarith [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)]
  exact (DOS.scaled_square hg hl hh.1).trans
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith [hh.1]) hh.2 2)
      (by norm_num : (0:ℝ) ≤ 1/2^72)).trans (by norm_num))

theorem Region.source (h : Region J g u ℓ) (U : Matrix V V ℝ) (e : V → ℝ)
    (hs : s ∈ Set.Icc 0 g) (ha : a ≤ 0.001*g) :
    ForceChoice U e s u a (10/g) 0 (2*g) (2*g) := by
  simp only [ForceChoice,Nat.cast_ofNat]
  left
  constructor <;> linarith only [hs.2,h.u8,h.pos,ha]

theorem Region.band (h : Region J g u ℓ) (hE : FreeModes J U e)
    (hj : ∀ i j, J i j = J j i) (hp : bipartite J η) (i : V) :
    bandLoss U e (10/g) 0 (2*g) i ≤ g*ℓ := by
  have hg := h.pos
  linarith only [h.toWeakBox.band hE hj hp (show 0 ≤ 2*g by positivity) i,
    mul_nonneg hg.le h.nonneg]

end Rep

end Kondo
