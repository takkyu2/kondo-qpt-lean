module

public import Kondo.InterpGain
public import Kondo.ModeTrace

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Interpolate

open Thermo Kondo.Path Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J K R : V → V → ℝ} {η : V → ℝ}
  {A B D X Y : Op V} {ω : Op V →ₗ[ℝ] ℝ}
  {g u a b c d r s t T ℓ : ℝ} {U : Matrix V V ℝ} {e : V → ℝ}

variable {P : V → V → ℝ} {f v x : V → ℝ}

def coeff (P : V → V → ℝ) (x : V → ℝ) (i j : V) := ∑ k, x k * P k i * P k j

theorem coeff_symm (P : V → V → ℝ) (x : V → ℝ) (i j : V) :
    coeff P x i j = coeff P x j i :=
  sum_congr rfl fun _ _ => by ring

theorem spectral (P : V → V → ℝ) (η x : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    form (coeff P x) η ω = ∑ k, x k * Readout.mass η ω (P k) := by
  simpa only [form,coeff,mul_assoc] using (Readout.wsum P ω η x).symm

theorem budget_scale (P : V → V → ℝ) (η f : V → ℝ) (ω : Op V →ₗ[ℝ] ℝ) :
    ω (FilterSpin.budget η (Readout.scale P f)) = ∑ k, (f k)^2 * Readout.mass η ω (P k) := by
  rw [FilterSpin.budget,map_sum]
  refine sum_congr rfl fun k _ => ?_
  have hh : Readout.dir η (Readout.scale P f k) = f k • Readout.dir η (P k) := by
    simp only [Readout.dir_sum,Readout.scale,Finset.smul_sum,smul_smul,mul_assoc]
  rw [hh,sq,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    Readout.mass,sq,mul_assoc]

theorem eigen_test (he : Readout.Eigen K P e) (η : V → ℝ)
    (hx : ∀ k, x k = e k * (f k*v k - (f k*v k)^2/2) - t/2*(f k)^2) :
    Test K (coeff P x) η (Readout.scale P f) (Readout.scale P v) t := by
  intro ω
  rw [spectral,he.operator,map_sum,budget_scale,Finset.mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [hx,map_smul,smul_eq_mul,Readout.mass]
  ring

end Interpolate

end Kondo
