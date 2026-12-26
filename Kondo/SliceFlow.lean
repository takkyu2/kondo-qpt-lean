module

public import Kondo.SliceDeriv

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Pulse

open Choi Fold

variable {T I : Type} [Fintype T] [Fintype I] [DecidableEq I] (o : T → ℕ)
    (A : Matrix I I ℝ) (C : T → Matrix I I ℝ) (t : ℝ)

/-- Remove the free propagator on the right. The clock s runs back from 1 to 0. -/
def strip (x : Bits T) (s : ℝ) :=
  exp ((s*t) • A) * (row I x * exp (((1-s)*t) • record o A C) *
    (port I (down T) * exp ((-t) • A)))

def moving (i : T) (s : ℝ) :=
  exp ((s*t) • A) * C i * exp ((-(s*t)) • A)

theorem strip_zero (x : Bits T) :
    strip o A C t x 0 = historyOp o A C t x * exp ((-t) • A) := by
  rw [strip,historyOp,half,zero_mul,zero_smul,exp_zero,Matrix.one_mul,sub_zero,one_mul]
  simp only [Matrix.mul_assoc]

theorem strip_final (x : Bits T) (hx : x ≠ down T) : strip o A C t x 1 = 0 := by
  rw [strip,sub_self,zero_mul,zero_smul,exp_zero,Matrix.mul_one,← Matrix.mul_assoc (row I x),
    row,port_id,ite_eq_right hx,Matrix.zero_mul,Matrix.mul_zero]

theorem strip_vac (s : ℝ) : strip o A C t (down T) s = 1 := by
  rw [strip,← inter_exp (row_empty o A C).symm,Matrix.mul_assoc (exp (((1-s)*t) • A)),
    ← Matrix.mul_assoc (row I (down T)),row,port_id,ite_eq_left rfl,Matrix.one_mul,
    ← Matrix.mul_assoc,← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
    ← add_smul,show s*t+(1-s)*t = t by ring,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _),
    ← add_smul,add_neg_cancel,zero_smul,exp_zero]

theorem strip_first (i : T) (s : ℝ) :
    HasDerivAt (strip o A C t (singleBit i)) ((-t) • moving A C t i s) s := by
  have hh := moving_deriv (row_single o A C i) (B := port I (down T) * exp ((-t) • A)) t s
  rw [Matrix.mul_assoc (C i),Matrix.mul_assoc (C i),turn_slice] at hh
  change HasDerivAt _ ((-t) • (moving A C t i s * strip o A C t (down T) s)) s at hh
  rw [strip_vac,Matrix.mul_one] at hh
  exact hh

end Pulse

end Kondo
