module

public import Kondo.DemandGain
public import Kondo.DemandCost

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

variable [Nonempty V]

theorem finite (ho : V → ℕ) (hj : ∀ i j, J i j = J j i) (hp : ∀ i, η i*η i = 1)
    (hg : 0 ≤ g) (u : ℝ) (ht : 0 < T) (hh : 0 ≤ h) :
    let n := (Fintype.card V:ℝ)
    let A := H ho J g u
    let ω := gibbs A T false
    0 ≤ free A T - free (A-h • M η) T ∧
    h * (n⁻¹ * ω (M η * M η)) ≤
      3*(free A T - free (A-h • M η) T) + 5*T + g := by
  intro n H₀ ρ
  have hs := H_trans ho J g u hj
  have hb : (H₀-h • M η)ᵀ = H₀-h • M η := by
    rw [transpose_sub,transpose_smul,trans,show H₀ᵀ = H₀ from hs]
  have hw : State ρ := FilterSpin.grand_state hs ht
  have hi : Isotropic ρ := thermal_rotation _ _ _ _ _ _
  have hv : 0 ≤ free H₀ T - free (H₀-h • M η) T := by
    have hh' := tangent hs hb ht
    change free _ _ ≤ _ + ρ (H₀-h • M η-H₀) at hh'
    rw [sub_right_comm,sub_self,zero_sub,map_neg,map_smul,iso_zero hi,smul_zero,
      neg_zero,add_zero] at hh'
    exact sub_nonneg.mpr hh'
  refine ⟨hv,?_⟩
  have h₁ := Info.measured hs hb ht
    (d:=tilt η) (fun i => lt_of_lt_of_le (by norm_num) (tilt_range hp i).1)
  let D := diagonal (tilt η)
  have h₂ := cost hw hp hj hg ho u n⁻¹
  dsimp only at h₁ h₂
  rw [← tilt_eq η] at h₂
  have he : D*D = diagonal fun x => tilt η x^2 := by
    simp only [D,diagonal_mul_diagonal,sq]
  rw [← he,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    map_sub,map_smul,smul_eq_mul] at h₁
  have hz := mass_high hw hp
  have hz' := mass_low hw η
  rw [← he] at hz hz'
  have hc : n⁻¹^2/2*(g/2*n) ≤ g := by
    have hn : 1 ≤ n := by unfold n; exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_pos (α:=V)).ne')
    field_simp [show 0 < n by linarith only [hn]]
    nlinarith only [hn,hg,mul_le_mul_of_nonneg_right hn hg]
  have hlog := log_cost hw hp
  have hgain := gain hw hi hp
  linarith only [h₁,h₂,hc,mul_le_mul_of_nonneg_left hlog ht.le,
    mul_le_mul_of_nonneg_left hgain hh,mul_le_mul_of_nonneg_right hz hv,mul_nonneg ht.le hz']

end OrderingField

end Kondo
