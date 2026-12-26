module

public import Kondo.CubeSign
public import Kondo.InterpRow
public import Kondo.InterpSpectral
public import Kondo.ModeCost

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo


/-- Positive-temperature estimate for a simultaneous family of spin measurements.
The absolute row bound controls the interaction during interpolation. -/
theorem cube_thermal_modes (m : ℕ) (g T : ℝ) (hg : 0 < g) (hg' : g ≤ 1/2^22)
    (ht : 0 < T) (htg : T ≤ g/40) :
    let K := freeK (cubeJ m) (g/20)
    let ω := gibbs (H (ordering _) (cubeJ m) g 0) T false
    ∀ P e, Readout.Eigen K P e → ∀ f v : Cube m → ℝ,
    let x := fun k => e k * (f k*v k - (f k*v k)^2/2) - T/g^2/2*(f k)^2
    (∀ i, ∑ j, |∑ k, x k * P k i * P k j| ≤ 100) →
    ∑ k, (x k * Readout.mass cubeColor ω (P k) -
      (f k^2/8 * Readout.load K cubeColor ω (P k) + e k * v k^2/2)) ≤
        0.05328*(Fintype.card (Cube m):ℝ)*exchangeErrorScale g := by
  intro K ω P e he f v x hr
  have h := Interpolate.cube m hg hg' ht htg (Interpolate.coeff_symm P x) hr
    (Interpolate.eigen_test (f := f) (v := v) he cubeColor fun _ => rfl)
  have hs (i j : Cube m) : 0 ≤ K i j * (cubeColor i * cubeColor j * zz ω i j) :=
    mul_nonneg ((cutoff_kernel cube_symm (cube_bip m) (show 0 < g/20 by positivity)).2.1 i j)
      ((cube_thermal_sign m g 0 T hg.le le_rfl ht).2 false i j)
  dsimp only at h
  rw [Interpolate.spectral] at h
  unfold K at he
  simp only [he.quadratic] at h
  unfold ω K at *
  rw [sum_sub_distrib,sum_add_distrib]
  linarith only [h,Readout.damage_scale hs P f]

end Kondo
