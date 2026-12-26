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

open Gas.Hub

theorem Region.field (d : Region g u T) {f : Cube m → ℝ} (hp : ∀ i, f i*f i = 1)
    (hh : 0 < h) (hl : h ≤ 2^23*g*T) :
    let A := H (ordering _) (cubeJ m) g u
    free A T - free (A-h • M f) T ≤ (256*h/T)*h*(Fintype.card (Cube m):ℝ) := by
  intro A
  obtain ⟨σ,δ,hδ,k⟩ := d.calm
  have he : h ≤ δ*T/128 := by
    linarith only [hl,mul_le_mul_of_nonneg_right hδ k.temp.le]
  have hf : ∀ j : Cube m, |f j| ≤ 1 := fun i => Gas.unit_abs (hp i)
  have hs := Calm.total (ordering_injective _) cube_symm (cube_bip m) k k.temp
    (Mesh.uniform_cube k.temp k.spos m) hf hh he
  rw [zero_smul,sub_zero,iso_zero (thermal_rotation _ _ _ _ _ _),sub_zero] at hs
  have ha : Aᵀ = A := H_trans _ _ _ _ cube_symm
  have hb : (A-h • M f)ᵀ = A-h • M f := by
    rw [transpose_sub,transpose_smul,ha,OrderingField.trans]
  have hv := tangent hb ha k.temp
  rw [sub_sub_cancel,map_smul,smul_eq_mul] at hv
  unfold A at *
  linarith only [hv,mul_le_mul_of_nonneg_left hs hh.le]

end Fluctuation

end Kondo
