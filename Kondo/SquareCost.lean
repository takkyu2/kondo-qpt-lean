module

public import Kondo.SquareState
public import Kondo.SquareExp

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

theorem cost_id (hw : State ω) (ha : Aᵀ = A) {D : Op V} (hd : Dᵀ = D) :
    2*(ω (D*A*D) - ω (D*D*A)) = ω (comm D (comm A D)) := by
  have he := hw.2.1 (D*(D*A))
  rw [transpose_mul,transpose_mul,ha,hd,Matrix.mul_assoc] at he
  simp only [comm,Matrix.sub_mul,Matrix.mul_sub,map_sub,Matrix.mul_assoc]
  linarith only [he]

theorem cost_envelope (hw : State ω) (hj : ∀ i j, J i j = J j i) (o : V → ℕ)
    (hg : 0 ≤ g) (u : ℝ) (hp : ∀ i, η i*η i = 1) (hs : 0 ≤ s) (h1 : s ≤ 1) (r : ℝ) :
    let D := diagonal (envelope η s r)
    let A := H o J g u
    ω (D*A*D) - ω (D*D*A) ≤ (g*s^2*(Fintype.card V:ℝ))*ω (D*D) := by
  intro D A
  have hd : Dᵀ = D := diagonal_transpose _
  have hz : 0 < ω (D*D) := by
    unfold D
    rw [diagonal_mul_diagonal]
    simpa only [sq] using positive_diag hw (d := envelope η s r) (fun _ => Real.exp_pos _)
  have hh := cost_id hw (H_trans o J g u hj) hd
  have ht := comm_envelope o J g u s r hp
  dsimp only at ht
  unfold D at *
  rw [ht,map_smul,smul_eq_mul] at hh
  have hv := mul_le_mul_of_nonneg_left (weighted_bound hw hd hz o J hg u hp)
    (spread_bound hs h1).1
  have he := mul_le_mul_of_nonneg_right (spread_bound hs h1).2
    (show 0 ≤ g/2*(Fintype.card V:ℝ)*ω (diagonal (envelope η s r)*diagonal
      (envelope η s r)) by positivity)
  unfold A
  linarith only [hh,hv,he, mul_nonneg (sq_nonneg s)
    (mul_nonneg (mul_nonneg hg (Nat.cast_nonneg (Fintype.card V))) hz.le)]

end Fluctuation

end Kondo
