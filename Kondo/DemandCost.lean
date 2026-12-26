module

public import Kondo.FSum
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

theorem measured_cost (hw : State ω) (ha : Aᵀ = A) (hx : Xᵀ = X) (s : ℝ) :
    let D := 1 + s • X
    ω (D*A*D) - ω (D*D*A) = (s^2/2)*ω (comm X (comm A X)) := by
  have ht := hw.2.1 (X*A)
  have he := hw.2.1 (X*(X*A))
  rw [transpose_mul,ha,hx] at ht
  rw [transpose_mul,transpose_mul,ha,hx,Matrix.mul_assoc] at he
  dsimp only
  simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
    smul_eq_mul,comm,map_sub,sub_mul,mul_sub,Matrix.mul_assoc]
  linarith only [congrArg (fun z => s*z) ht,congrArg (fun z => s^2*z) he]

theorem cost (hw : State ω) (hp : ∀ i, η i*η i = 1) (hj : ∀ i j, J i j = J j i)
    (hg : 0 ≤ g) (o : V → ℕ) (u : ℝ) (s : ℝ) :
    let D := 1 + s • M η
    let A := H o J g u
    ω (D*A*D) - ω (D*D*A) ≤ (s^2/2)*(g/2*(Fintype.card V:ℝ)) := by
  have he := f_sum_bound o J g u η hg hw
  simp only [sq,hp,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  have ht : (M η)ᵀ = M η := by rw [diag_M,diagonal_transpose]
  exact (measured_cost hw (H_trans _ _ _ _ hj) ht s).trans_le
    (mul_le_mul_of_nonneg_left he (by positivity))

end OrderingField

end Kondo
