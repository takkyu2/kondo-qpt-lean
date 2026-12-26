module

public import Kondo.AmpLeg

@[expose] public section

noncomputable section

open Classical Matrix Finset
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate ComplexOrder

namespace Kondo

open Resp Kondo.Flow

variable {V : Type} [Fintype V] {o : V → ℕ} {J : V → V → ℝ} {g u : ℝ}
  {A : Op V} {T b d m : ℝ}

theorem turn_lower (t s : Bool) : turn t * lower s = lower s * turn t := by
  have h := congrArg Matrix.transpose (turn_ct (!t) s).symm
  cases t <;> simpa [turn] using h

theorem turn_even (t : Bool) : EvenLocal (turn t) := by
  rw [EvenLocal,parityQ,charge_square,sub_mul,mul_sub,mul_one,one_mul,smul_mul_assoc,
    mul_smul_comm]
  cases t <;> simp +decide [turn,raiseS,transpose_add,mul_add,add_mul,E_mul]

theorem turn_z (t : Bool) : comm locZ (turn t) = (-signBit t) • turn t := by
  rw [comm,z_diag]
  cases t <;> simp +decide [signBit,turn,raiseS,transpose_add,
    mul_add,add_mul,mul_sub,sub_mul,E_mul] <;> module

def flipper (j : V) (t : Bool) := atSite j (comm locZ (turn t))

theorem flip_car (j : V) (t : Bool) :
    flipper j t * (flipper j t)ᵀ + (flipper j t)ᵀ * flipper j t = 1 := by
  rw [flipper,lift_transpose,← lift_mul,← lift_mul,← lift_add,← lift_one j]
  congr 1
  rw [turn_z,identity8]
  cases t <;> simp +decide [turn,raiseS,signBit,transpose_add,mul_add,add_mul,E_mul] <;> abel

theorem flip_c (o : V → ℕ) (j i : V) (t s : Bool) :
    flipper j t * c o i s = c o i s * flipper j t := by
  rw [flipper,turn_z,lift_smul,smul_mul_assoc,mul_smul_comm]
  congr 1
  by_cases h : j = i
  · subst j
    rw [c,← mul_assoc,← jw_here,mul_assoc,← lift_mul,turn_lower,lift_mul,mul_assoc]
  exact site_even_c o h (turn_even t) s

theorem flipt_c (o : V → ℕ) (j i : V) (t s : Bool) :
    (flipper j t)ᵀ * c o i s = c o i s * (flipper j t)ᵀ := by
  have h : (flipper j t)ᵀ = -flipper j (!t) := by
    simp only [flipper,turn_z,lift_smul,transpose_smul,lift_transpose]
    cases t <;> simp [turn,signBit]
  rw [h,neg_mul,mul_neg,flip_c]

end Kondo
