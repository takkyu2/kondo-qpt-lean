module

public import Kondo.SpinVal
public import Kondo.ProbePoint

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace OrderingField

open Thermo Readout

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {η : V → ℝ}
  {A X : Op V} {ω : Op V →ₗ[ℝ] ℝ} {g u T h s r : ℝ} {m : ℕ}

theorem diag_nonneg (hw : State ω) {f : Config V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    0 ≤ ω (diagonal f) := by
  let d (x : Config V) := Real.sqrt (f x)
  have he : (fun i => d i*d i) = f := funext fun i => Real.mul_self_sqrt (hf i)
  have ht := hw.2.2 (diagonal d)
  rw [diagonal_transpose,diagonal_mul_diagonal] at ht
  exact he ▸ ht

theorem diag_le (hw : State ω) {f t : Config V → ℝ} (hf : ∀ x, f x ≤ t x) :
    ω (diagonal f) ≤ ω (diagonal t) := by
  have hh := diag_nonneg hw (f:=fun i => t i - f i) (fun x => sub_nonneg.mpr (hf x))
  rw [← diagonal_sub,map_sub] at hh
  exact sub_nonneg.mp hh

theorem diag_const (hw : State ω) (b : ℝ) : ω (diagonal fun _ => b) = b := by
  have he : diagonal (fun _ => b) = b • (1 : Op V) := by
    ext i j
    by_cases h : i=j <;> simp [h]
  rw [he,map_smul,hw.1,smul_eq_mul,mul_one]

theorem value_bound (hp : ∀ i, η i * η i = 1) (x : Config V) :
    |value η x| ≤ (Fintype.card V:ℝ)/2 := by
  have hv (i : V) : |spinVal i x| = 1/2 := by
    unfold spinVal Fold.zval
    cases Fold.spin (x i) <;> norm_num [Fold.num]
  have hh (i : V) : |η i| = 1 := by rw [← Real.sqrt_sq_eq_abs,sq,hp,Real.sqrt_one]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,hv,hh,one_mul,sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem iso_zero (hi : Isotropic ω) (η : V → ℝ) : ω (M η) = 0 := by
  have hv (i : V) : ω (atSite i locZ) = 0 := by
    have he := hi (atSite i raiseSᵀ)
    rw [total_local,z_plus,lift_smul,map_smul,smul_eq_mul] at he
    linarith
  simp only [M,map_sum,map_smul,hv,smul_zero,sum_const_zero]

theorem trans (η : V → ℝ) : (M η)ᵀ = M η := by rw [diag_M,diagonal_transpose]

end OrderingField

end Kondo
