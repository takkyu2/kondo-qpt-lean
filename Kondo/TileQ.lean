module

public import Kondo.TileLimit
public import Kondo.DemandScale
public import Kondo.DemandField
public import Kondo.Color

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Tiling

open Thermo

variable {V W D : Type} [Fintype V] [Fintype W] [Fintype D] {e : D × V ≃ W}
  {o p : V → ℕ} {J : V → V → ℝ} {η : V → ℝ} {A B : Op V}
  {g u h T : ℝ} {m n l : ℕ}

def densityQ (g u T h : ℝ) (c : Bool) (m : ℕ) :=
  OrderingField.energyQ (magnetic m g u h) T c/(Fintype.card (Cube m):ℝ)

theorem density_le (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) (m : ℕ) :
    density g u T h m ≤ densityQ g u T h c m ∧
    densityQ g u T h c m ≤ density g u T h m + 4*T/((4*m+6:ℕ):ℝ) := by
  have hv := Cubic.volume m
  obtain ⟨h₁,h₂⟩ := OrderingField.side (ordering_injective _) cube_symm (cube_bip m) hg hu ht h c
  refine ⟨div_le_div_of_nonneg_right h₁ hv.le,?_⟩
  apply (div_le_div_of_nonneg_right h₂ hv.le).trans
  rw [add_div]
  apply add_le_add_right
  have hh := OrderingField.log_price m
  rw [Cubic.volume_eq] at hh ⊢
  let x := ((4*m+6:ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (by omega : 1 ≤ 4*m+6)
  have hp : 0 < x := by linarith only [hx]
  rw [div_le_div_iff₀ (by positivity) hp]
  have hv := mul_le_mul_of_nonneg_left hh (mul_pos ht hp).le
  linarith only [hv,mul_nonneg (mul_pos ht (sq_pos_of_pos hp)).le (sub_nonneg.mpr hx)]

theorem q_law (hg : 0 ≤ g) (hu : 0 ≤ u) (ht : 0 < T) (h : ℝ) (c : Bool) :
    Tendsto (densityQ g u T h c) atTop (𝓝 (limit g u T h)) := by
  have hh := limit_law ht g u h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh
    (by simpa using hh.add (vanishes (4*T)))
    (fun m => (density_le hg hu ht h c m).1)
    (fun m => (density_le hg hu ht h c m).2)

end Tiling

end Kondo
