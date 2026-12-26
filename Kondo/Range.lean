module

public import Kondo.Species

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {i j k : V} {I : Pattern V}
  {A B : Op V} {Y Z : Atom} {η : V → ℝ}


def etaProj (i j : V) := (1/2 : ℝ) • etaCap i j

theorem eta_symm (h : i ≠ j) : etaProj i j = etaProj j i := by
  rw [etaProj,eta_cap_swap h,etaProj]
theorem eta_trans (h : i ≠ j) : (etaProj i j)ᵀ = etaProj i j := by
  rw [etaProj,transpose_smul,eta_cap_trans h]
theorem eta_sq (h : i ≠ j) : etaProj i j * etaProj i j = etaProj i j := by
  rw [etaProj,smul_mul_assoc,mul_smul_comm,eta_cap_square h]
  module

theorem eta_QQ (h : i ≠ j) : etaProj i j * (Q i * Q j) = etaProj i j := by
  rw [etaProj,smul_mul_assoc,eta_cap_QQ h]

theorem QQ_eta (h : i ≠ j) : Q i * Q j * etaProj i j = etaProj i j := by
  simpa only [transpose_mul,eta_trans h,Q_trans,Q_comm h.symm] using
    congrArg Matrix.transpose (eta_QQ h)

theorem bond_pair (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * bond o i j * (Q i * Q j) = (4:ℝ) • etaProj i j := by
  rw [bond_square_QQ ho h,etaProj]
  module

theorem gram_support {X E : Op V} {d : ℝ} (he : E * E = E)
    (hx : Xᵀ * X = d • E) : X * E = X := by
  symm
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have hh : Xᵀ * (X - X * E) = 0 := by
    rw [mul_sub,← mul_assoc,hx,smul_mul_assoc,he,sub_self]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,transpose_sub,transpose_mul,
    sub_mul,mul_assoc Eᵀ,hh,mul_zero,sub_zero,trace_zero]

theorem bond_eta (ho : Function.Injective o) (h : i ≠ j) :
    bond o i j * etaProj i j = bond o i j * (Q i * Q j) := by
  have he : (bond o i j * (Q i * Q j))ᵀ * (bond o i j * (Q i * Q j)) =
      (4:ℝ) • etaProj i j := by
    rw [transpose_mul,bond_trans,qq_trans h,mul_assoc,← mul_assoc (bond o i j),
      bond_pair ho h,mul_smul_comm,QQ_eta h]
  have hh := gram_support (eta_sq h) he
  rw [mul_assoc,QQ_eta h] at hh
  exact hh

theorem eta_bond (ho : Function.Injective o) (h : i ≠ j) :
    etaProj i j * bond o i j = Q i * Q j * bond o i j := by
  have he := congrArg Matrix.transpose (bond_eta ho h)
  rw [transpose_mul,transpose_mul,bond_trans,qq_trans h,eta_trans h] at he
  exact he

theorem P_bond_sq (ho : Function.Injective o) (h : i ≠ j) :
    P i * (bond o i j * bond o i j) * P i = P i := by
  simpa using (vac_input h).full ho h

theorem P_bond_return (ho : Function.Injective o) (h : i ≠ j) :
    P i * (bond o i j * P j * bond o i j) * P i = (1/4 : ℝ) • (P i * Q j) := by
  simpa using (vac_input h).right ho h

theorem P_isometry (ho : Function.Injective o) (h : i ≠ j) {X : Op V}
    (hl : X * P i = X) (hr : P i * X = X) (hs : X * X = X) :
    X * (bond o i j * bond o i j) * X = X := by
  have he := congrArg (fun A => X * A * X) (P_bond_sq ho h)
  rw [← mul_assoc,← mul_assoc,hl,mul_assoc _ (P i),hr,hs] at he
  exact he

theorem proj_image {X : Op V} (h : X * (B * B) * X = X) :
    B * X * B * (B * X * B) = B * X * B := by
  rw [← mul_assoc,← mul_assoc, mul_assoc _ B B,mul_assoc B X,
    mul_assoc B (X * (B * B)),h]

theorem proj_trace {X : Op V} (hx : X * X = X) (h : X * (B * B) * X = X) :
    trace (B * X * B) = trace X := by
  calc
    _ = trace (X * (B * B) * X) := by
      rw [trace_mul_cycle B X B,trace_mul_comm (B*B) X,
        trace_mul_comm (X * (B * B)) X,← mul_assoc X X,hx]
    _ = _ := by rw [h]

end Kondo
