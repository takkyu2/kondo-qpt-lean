module

public import Kondo.Eom

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}

def nBar (s : Bool) := (lower s)ᵀ * lower s - (1/2:ℝ) • (1 : Atom)

def turn (s : Bool) := if s then raiseS else raiseSᵀ

def diagForce (g u : ℝ) (s : Bool) :=
  (signBit s*g/2) • locZ + u • nBar (!s)

theorem local_split (g u : ℝ) (s : Bool) :
    localForce g u s = diagForce g u s * lower s +
      (g/2) • (turn s * lower (!s)) := by
  unfold localForce vertex diagForce
  rw [comm,exchange_split,z_diag,charge_square]
  cases s <;> simp +decide [turn,nBar,lower,raiseS,singlet,transpose_add,transpose_sub,
    mul_add,add_mul,mul_sub,sub_mul,E_mul] <;> module

@[simp] theorem nBar_trans (s : Bool) : (nBar s)ᵀ = nBar s := by simp [nBar]

@[simp] theorem diagForce_trans (g u : ℝ) (s : Bool) :
    (diagForce g u s)ᵀ = diagForce g u s := by simp [diagForce]

theorem nBar_lower (s : Bool) : nBar (!s) * lower s = lower s * nBar (!s) := by
  cases s <;> simp +decide [lower,nBar,transpose_add,transpose_sub,add_mul,mul_add,
    mul_sub,sub_mul,E_mul] <;> module

theorem nBar_z (s : Bool) : nBar s * locZ = locZ * nBar s := by
  have he := congrArg Matrix.transpose (z_lower s)
  rw [transpose_mul,transpose_mul,z_trans] at he
  rw [nBar,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,
    mul_assoc,← z_lower,← mul_assoc,he,mul_assoc]

theorem diagForce_lower (g u : ℝ) (s : Bool) :
    diagForce g u s * lower s = lower s * diagForce g u s := by
  simp only [diagForce,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,z_lower,nBar_lower]

theorem turn_ct (s t : Bool) : turn s * (lower t)ᵀ = (lower t)ᵀ * turn s := by
  cases s <;> cases t <;> simp +decide [turn,raiseS,lower,mul_add,add_mul,
    transpose_add,transpose_sub,sub_mul,mul_sub,E_mul] <;> abel

theorem force_anti_local (g u : ℝ) (s : Bool) :
    anti (lower s)ᵀ (localForce g u s) = diagForce g u s := by
  have he := congrArg Matrix.transpose (diagForce_lower g u s)
  rw [transpose_mul,transpose_mul,diagForce_trans] at he
  have h (X : Atom) (hx : (lower s)ᵀ * X = X * (lower s)ᵀ) (t : Bool) :
      (lower s)ᵀ * (X * lower t) + X * lower t * (lower s)ᵀ =
        X * (if t = s then 1 else 0) := by
    rw [← mul_assoc,hx,mul_assoc,mul_assoc,← mul_add,add_comm _ (lower t * _)]
    simpa using congrArg (X * ·) (local_mixed t s)
  rw [anti,local_split,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,add_add_add_comm,
    ← smul_add,h _ he,h _ (turn_ct _ _).symm]
  simp

theorem force_anti (ho : Function.Injective o) (i j : V) (s : Bool) :
    anti (c o i s)ᵀ (force o g u j s) =
      if i = j then atSite j (diagForce g u s) else 0 := by
  by_cases hij : i = j
  · subst i
    rw [ite_eq_left rfl,c_trans,force,anti,left_string,left_string,← lift_add]
    exact congrArg (atSite j) (force_anti_local _ _ _)
  rw [ite_eq_right hij]
  have he := place_swap (o := o) ho hij (lower_odd s).transpose (force_graded g u s)
  simp only [Bool.and_self,sign_true,neg_one_smul,place_true] at he
  rw [anti,c_trans,force,he,neg_add_cancel]

end Kondo
