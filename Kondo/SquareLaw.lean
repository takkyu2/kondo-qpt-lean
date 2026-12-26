module

public import Kondo.SquareCost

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

theorem envelope_log (η : V → ℝ) (s r : ℝ) :
    let d := envelope η s r
    let D := diagonal d
    diagonal (fun i => d i^2 * Real.log (d i^2)) =
      (2*s) • (D*M η*D) - r • (D*D) := by
  intro d D
  unfold D
  rw [diag_M,diagonal_mul_diagonal,diagonal_mul_diagonal,diagonal_mul_diagonal,
    ← diagonal_smul,← diagonal_smul,diagonal_sub]
  congr 1
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,d,envelope,Real.log_pow,Real.log_exp,
    Nat.cast_ofNat]
  ring

theorem envelope_law (hj : ∀ i j, J i j = J j i) (o : V → ℕ) (hg : 0 ≤ g)
    (u : ℝ) (ht : 0 < T) (hp : ∀ i, η i*η i = 1) (hs : 0 ≤ s) (h1 : s ≤ 1)
    (r : ℝ)
    (hb : free (H o J g u) T - free (H o J g u-(2*T*s) • M η) T +
      g*s^2*(Fintype.card V:ℝ) ≤ T*r) :
    gibbs (H o J g u) T false (diagonal fun i =>
      Real.exp (2*s*value η i - r)) ≤ 1 := by
  let D := diagonal (envelope η s r)
  let A := H o J g u
  let B := A-(2*T*s) • M η
  have ha : Aᵀ = A := H_trans _ _ _ _ hj
  have ht' : Bᵀ = B := by rw [show B = _ from rfl,transpose_sub,transpose_smul,ha,
    OrderingField.trans]
  have hw := FilterSpin.grand_state ha ht
  have hz : 0 < gibbs A T false (D*D) := by
    unfold D
    rw [diagonal_mul_diagonal]
    simpa only [sq] using positive_diag hw (d := envelope η s r) (fun _ => Real.exp_pos _)
  have he := Info.measured ha ht' ht (d := envelope η s r) (fun _ => Real.exp_pos _)
  dsimp only at he
  have hm : diagonal (fun i => (envelope η s r i)^2) = D*D := by
    simp only [D,diagonal_mul_diagonal,sq]
  have hv : diagonal (fun i => Real.exp (2*s*value η i - r)) = D*D := by
    unfold D
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    rw [envelope,← Real.exp_add]
    congr 1
    ring
  have hc := cost_envelope hw hj o hg u hp hs h1 r
  dsimp only at hc
  rw [hm,envelope_log,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  unfold B at he
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
    map_sub,map_smul,smul_eq_mul] at he
  rw [hv]
  unfold D A at *
  exact le_of_mul_le_mul_left (by
    linarith only [he,hc,mul_le_mul_of_nonneg_right hb hz.le]) ht

end Fluctuation

end Kondo
