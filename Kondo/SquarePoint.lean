module

public import Kondo.SquareRange

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Fluctuation

open Kondo.Flow

open Thermo Readout OrderingField

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {ω : Op V →ₗ[ℝ] ℝ} {A B : Op V} {g u T h s δ : ℝ} {m : ℕ}

theorem Region.point (d : Region g u T) {f : Cube m → ℝ} (hp : ∀ i, |f i| ≤ 1)
    (hh : 0 < h) (hl : h ≤ 2^23*g*T) (i : Cube m) :
    let A := H (ordering _) (cubeJ m) g u
    |gibbs (A-h • M f) T false (atSite i locZ)| ≤ 256*h/T := by
  intro A
  obtain ⟨σ,δ,hδ,k⟩ := d.calm
  have he : h ≤ δ*T/128 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hδ k.temp.le]
  have hs := Gas.Hub.Calm.at_site (ordering_injective _) cube_symm (cube_bip m) k k.temp
    (Mesh.uniform_cube k.temp k.spos m) hp hh he i
  have hz : gibbs A T false (atSite i locZ) = 0 := by
    have hi : Isotropic (gibbs A T false) := thermal_rotation _ _ _ _ _ _
    have he := hi (atSite i raiseSᵀ)
    rw [total_local,z_plus,lift_smul,map_smul,smul_eq_mul] at he
    linarith only [he]
  unfold A at *
  rw [zero_smul,sub_zero,hz,sub_zero] at hs
  exact hs

end Fluctuation

end Kondo
