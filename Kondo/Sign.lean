module

public import Kondo.Cluster

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

def localParity : Atom := -(diagonal parity)
def gamma (V : Type) [Fintype V] : Op V := tensorOp fun _ => localParity

theorem parity_even : EvenLocal localParity := by
  simp [EvenLocal, localParity]

theorem parity_part (a : Tag) : localParity * part a =
    (if a = 2 then (-1:ℝ) else 1) • part a := by
  have hc : charge * charge * part a = if a = 2 then part a else 0 := by
    change part 2 * part a = _
    rw [part_mul]
    by_cases h : a = 2 <;> simp [h,eq_comm]
  rw [localParity, parityQ, neg_mul, sub_mul, one_mul, smul_mul_assoc, hc]
  split <;> simp
  module

variable {V : Type} [Fintype V] {o : V → ℕ} {I : Pattern V} {A B : Op V}

theorem tensor_factors (A : V → Atom) (t : V → ℝ) :
    tensorOp (fun i => t i • A i) = (∏ i, t i) • tensorOp A := by
  ext x y
  simp only [tensorOp_apply, Matrix.smul_apply, smul_eq_mul, prod_mul_distrib]

theorem gamma_block (I : Pattern V) : gamma V * block I = signPat I • block I := by
  simp only [gamma, block, tensorOp_mul, parity_part]
  exact tensor_factors _ _

@[simp] theorem gamma_trans (V : Type) [Fintype V] : (gamma V)ᵀ = gamma V := by
  simp [gamma, localParity]

theorem block_gamma (I : Pattern V) : block I * gamma V = signPat I • block I := by
  simpa using congrArg Matrix.transpose (gamma_block I)

@[simp] theorem signPat_zero : signPat (0 : Pattern V) = 1 := by simp [signPat]

@[simp] theorem gamma_vac (V : Type) [Fintype V] : gamma V * block 0 = block 0 := by
  rw [gamma_block, signPat_zero, one_smul]

theorem gamma_swap (o : V → ℕ) (i : V) {p : Bool} {X : Atom} (h : Graded p X) :
    place o i p X * gamma V = signBit p • (gamma V * place o i p X) := by
  have he : X * localParity = signBit p • (localParity * X) := by
    rw [localParity, neg_mul, mul_neg, h, smul_neg, smul_smul, sign_square, one_smul]
  have hh : atSite i X * gamma V = signBit p • (gamma V * atSite i X) := by
    let g : V → Atom := fun _ => localParity
    let f := Function.update g i (localParity * X)
    have hm : Function.update g i (X * localParity) =
        Function.update f i (signBit p • f i) := by
      simp [f,he]
    change atSite i X * tensorOp g = signBit p • (tensorOp g * atSite i X)
    rw [local_tensor, tensor_local]
    change tensorOp (Function.update g i (X * localParity)) = signBit p • tensorOp f
    rw [hm, tensor_scale]
  cases p
  · exact hh
  · have hc : jw o i * gamma V = gamma V * jw o i :=
      jw_tensor_even o i _ fun _ => parity_even
    rw [place_true, mul_assoc, hh, mul_smul_comm, ← mul_assoc (jw o i), hc, mul_assoc]

theorem word_gamma (o : V → ℕ) (x : Config V) :
    word o x * gamma V = signPat (tags x) • (gamma V * word o x) := by
  apply braid_word o x (gamma V) true
  intro i
  simpa [maker] using gamma_swap o i (stepUp_graded (x i))

theorem gamma_CAR (o : V → ℕ) (i : V) (s : Bool) :
    c o i s * gamma V = -(gamma V * c o i s) := by
  simpa [c] using gamma_swap o i (lower_odd s)

theorem gamma_CT (o : V → ℕ) (i : V) (s : Bool) :
    (c o i s)ᵀ * gamma V = -(gamma V * (c o i s)ᵀ) := by
  simpa [c_trans] using gamma_swap o i (lower_odd s).transpose

theorem gamma_kinetic (o : V → ℕ) (J : V → V → ℝ) :
    Commute (gamma V) (kinetic o J) := by
  have he (i j : V) (s : Bool) :
      (c o i s)ᵀ * c o j s * gamma V = gamma V * ((c o i s)ᵀ * c o j s) := by
    rw [mul_assoc, gamma_CAR, mul_neg, ← mul_assoc, gamma_CT, neg_mul, neg_neg, mul_assoc]
  change _ * _ = _ * _
  simp only [kinetic, mul_neg, neg_mul, Finset.sum_mul, Finset.mul_sum, mul_smul_comm,
    smul_mul_assoc, he]

end Kondo
