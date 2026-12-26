module

public import Kondo.CubeThermalModes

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

open FilterSpin

variable {P : V → V → ℝ} {f v x : V → ℝ}

theorem adjusted_eq (hk : ∀ i j, K i j = K j i) (hi : Isotropic ω)
    (F : V → V → ℝ) (R : V → V → ℝ) :
    ω (rkky (adjusted K R η F) η) =
      ω (rkky K η) + Readout.damage F K η ω - form R η ω := by
  simp only [rkky,map_sum,map_smul,smul_eq_mul,hi.pair,pairWeight,Readout.damage,form,
    adjusted,← sum_add_distrib,← sum_sub_distrib,Nat.cast_ofNat]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hk j i]
  ring

theorem under (he : Readout.Eigen K P e) (hk : ∀ i j, K i j = K j i)
    (hx : ∀ k, x k ≤ e k * (f k*v k - (f k*v k)^2/2) - T/2*(f k)^2)
    (ht : 0 < T) (hc : ∀ z, free (rkky K η) T ≤ free (bentSpin K η z) T) :
    free (rkky K η) T ≤ free (rkky (adjusted K (coeff P x) η (Readout.scale P f)) η) T +
      ∑ k, e k * v k^2/2 := by
  let z := fun k => e k * (f k*v k - (f k*v k)^2/2) - T/2*(f k)^2
  let F := Readout.scale P f
  let G := Readout.scale P v
  let U := adjusted K (coeff P x) η F
  let ρ := gibbs (rkky U η) T false
  have hi : Isotropic ρ := iso_state U η ht
  have hw : State ρ := grand_state (rkky_trans U η) ht
  have hl : form (coeff P x) η ρ ≤ form (coeff P z) η ρ := by
    rw [spectral,spectral]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hx k) (Readout.mass_nn hw _ _)
  have hb : ρ (tuned K η F G T) ≤ ρ (rkky U η) := by
    have hh := measured hk (eigen_test (f := f) (v := v) (x := z) he η fun _ => rfl)
    unfold U
    rw [← hh _ hi,adjusted_eq hk hi,adjusted_eq hk hi]
    exact sub_le_sub_left hl _
  have hh := tangent (rkky_trans U η) (tuned_symm F G K η T) ht
  rw [map_sub] at hh
  have hq : free (tuned K η F G T) T ≤ free (rkky U η) T :=
    hh.trans (add_le_of_nonpos_right (sub_nonpos.mpr hb))
  have h := FilterSpin.estimate F G ht hc
  simp only [G,he.quadratic] at h
  exact h.trans (add_le_add_left hq _)


end Interpolate

end Kondo
