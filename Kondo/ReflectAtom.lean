module

public import Kondo.SpinMirror
public import Kondo.Graded

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

/-- The two-particle sign on the side with reversed site order. -/
def double : Atom :=
  E 0 0 + E 1 1 + E 2 2 + E 3 3 + E 4 4 + E 5 5 - E 6 6 - E 7 7

/-- Particle-hole exchange, localized spin reversal and a gauge sign on the other side. -/
def particle (t : ℝ) : Atom :=
  t • (E 3 2 + E 2 3 - E 0 1 - E 1 0) + (E 7 4 + E 4 7 - E 6 5 - E 5 6)

def onsite (g u : ℝ) : Atom := g • exchange + (u/2) • (charge * charge)

variable {t : ℝ}

theorem double_t : doubleᵀ = double := by simp [double,transpose_add,transpose_sub]

theorem particle_t (t : ℝ) : (particle t)ᵀ = particle t := by
  simp only [particle,transpose_add,transpose_sub,transpose_smul,E_trans]
  module

theorem double_sq : double * double = 1 := by
  rw [identity8]
  simp +decide [double,add_mul,sub_mul,mul_add,mul_sub,E_mul]

theorem particle_sq (ht : t*t = 1) : particle t * particle t = 1 := by
  rw [identity8]
  simp +decide [particle,add_mul,sub_mul,mul_add,mul_sub,E_mul,smul_smul,ht]
  module

theorem double_c (s : Bool) :
    double * lower s = diagonal parity * lower s * double := by
  rw [parityQ,charge_square]
  cases s <;> simp +decide [double,lower,add_mul,sub_mul,mul_add,mul_sub,
    E_mul] <;> module

theorem particle_c (ht : t*t = 1) (s : Bool) :
    (lower s)ᵀ * particle t = t • (particle t * lower s) := by
  cases s <;> simp +decide [particle,lower,add_mul,sub_mul,mul_add,mul_sub,
    E_mul,transpose_add,transpose_sub,smul_add,
    smul_sub,smul_smul,ht] <;> module

theorem double_q : double * (charge * charge) = charge * charge * double := by
  rw [charge_square]
  simp +decide [double,add_mul,sub_mul,mul_add,mul_sub,E_mul]
  abel

theorem particle_q (t : ℝ) :
    charge * charge * particle t = particle t * (charge * charge) := by
  rw [charge_square]
  simp +decide [particle,add_mul,sub_mul,mul_add,mul_sub,E_mul]
  abel

theorem double_h (g u : ℝ) : double * onsite g u = onsite g u * double := by
  have h : double * singlet = singlet * double := by
    simp +decide [double,singlet,add_mul,sub_mul,mul_add,mul_sub,E_mul]
    module
  simp only [onsite,exchange_split,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    mul_sub,sub_mul,mul_one,one_mul,double_q,h]

theorem particle_h (t g u : ℝ) : (onsite g u)ᵀ * particle t = particle t * onsite g u := by
  have h : singlet * particle t = particle t * singlet := by
    simp +decide [particle,singlet,add_mul,sub_mul,mul_add,mul_sub,E_mul]
    module
  simp only [onsite,exchange_split,transpose_add,transpose_smul,transpose_sub,transpose_one,
    transpose_mul,charge_trans,singlet_trans,mul_add,add_mul,smul_mul_assoc,mul_smul_comm,
    mul_sub,sub_mul,mul_one,one_mul,particle_q,h]

theorem particle_z (t : ℝ) : locZᵀ * particle t = particle t * (-locZ) := by
  rw [z_trans,z_diag]
  simp +decide [particle,add_mul,sub_mul,mul_add,mul_sub,mul_neg,E_mul]
  module

theorem double_z : double * locZ = locZ * double := by
  rw [z_diag]
  simp +decide [double,add_mul,sub_mul,mul_add,mul_sub,E_mul]
  module

end Clifford

end Kondo
