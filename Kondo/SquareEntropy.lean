module

public import Kondo.SquareTilt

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

theorem test_gain (hw : State ω) (hi : Isotropic ω) (hp : ∀ i, η i*η i = 1)
    (hs : 0 ≤ s) (hn : s*(Fintype.card V:ℝ) ≤ 1/10) :
    1.95*s*ω (M η*M η) ≤ ω (diagonal (test η s)*M η*diagonal (test η s)) := by
  have he : ω (M η + (1.95*s) • (M η*M η)) = 1.95*s*ω (M η*M η) := by
    rw [map_add,map_smul,iso_zero hi,zero_add,smul_eq_mul]
  rw [← he,diag_M,diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal,
    ← diagonal_smul,diagonal_add]
  apply diag_le hw
  intro x
  have hh := mul_le_mul_of_nonneg_left (range hp hs hn x).1
    (mul_nonneg hs (sq_nonneg (value η x)))
  simp only [Pi.smul_apply,smul_eq_mul]
  unfold test at hh ⊢
  linarith only [hh]

/-- Apply the variational measurement inequality at an arbitrarily small
positive tilt. The entropy cost vanishes quadratically with the tilt. -/
theorem measure (ha : Aᵀ = A) (ht : 0 < T)
    (hi : Isotropic (gibbs A T false)) (hp : ∀ i, η i*η i = 1)
    (hs : 0 ≤ s) (hn : s*(Fintype.card V:ℝ) ≤ 1/10) (hh : 0 ≤ h) :
    let ρ := gibbs A T false
    (1.95*s*h-3.1*T*s^2) * ρ (M η*M η) ≤
      9/8*(free A T - free (A-h • M η) T) + s^2*dirichlet A ρ (M η) := by
  intro ρ
  let B := A-h • M η
  have hB : Bᵀ = B := by
    rw [show B = A-h • M η from rfl,transpose_sub,transpose_smul,OrderingField.trans,ha]
  have hw : State ρ := FilterSpin.grand_state ha ht
  have hv : 0 ≤ free A T - free B T := by
    have he := tangent ha hB ht
    unfold B at he
    rw [sub_right_comm,sub_self,zero_sub,map_neg,map_smul,iso_zero hi,smul_zero,
      neg_zero,add_zero] at he
    exact sub_nonneg.mpr he
  have hm := Info.measured ha hB ht (d := test η s) (fun i =>
    lt_of_lt_of_le (by norm_num) (range hp hs hn i).1)
  have hc := measured_cost hw ha (OrderingField.trans η) s
  dsimp only at hm hc
  rw [← test_eq η] at hc
  have he : diagonal (test η s)*diagonal (test η s) =
      diagonal fun x => test η s x^2 := by simp [diagonal_mul_diagonal,sq]
  rw [he] at hc
  unfold B at hm hv
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,map_sub,map_smul,
    smul_eq_mul] at hm
  have hl := mul_le_mul_of_nonneg_left (test_log hw hp hs hn) ht.le
  have hg := mul_le_mul_of_nonneg_left (test_gain hw hi hp hs hn) hh
  have hv' := mul_le_mul_of_nonneg_right (test_mass hw hp hs hn) hv
  unfold ρ at *
  unfold dirichlet
  norm_num only [Nat.cast_ofNat] at *
  linarith only [hm,hc,hl,hg,hv']

end Fluctuation

end Kondo
