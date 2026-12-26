module

public import Kondo.RouteBase

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Routes

open DOS Real
open scoped ComplexConjugate

variable {m n l i j r : ℕ} {s d g q : ℝ}

def castZ (m : ℕ) (z : Z) : Cube m := fun a => (z a : Period m)
def loc (m : ℕ) (t z : Z) : Cube m := castZ m (z+z+t)
def parity (z : Z) : ℝ := if (∑ a, z a) % 2 = 0 then 1 else -1

theorem parity_sq (z : Z) : parity z ^ 2 = 1 := by unfold parity; split <;> norm_num

theorem parity_zero : parity 0 = 1 := by simp [parity]

theorem sum_E (a : Axis) : (∑ b, E a b) = 1 := by simp [E,Pi.single_apply]

theorem parity_step (z : Z) (a : Axis) :
    parity (z+E a) = -parity z ∧ parity (z-E a) = -parity z := by
  simp only [parity,Pi.add_apply,Pi.sub_apply,sum_add_distrib,sum_sub_distrib,sum_E]
  constructor <;> split <;> split <;> norm_num
  all_goals omega

theorem cast_E (m : ℕ) (a : Axis) : castZ m (E a) = delta (a,true) := by
  ext b
  by_cases hb : b=a <;> simp [castZ,E,delta,hb]

theorem cast_add (m : ℕ) (z y : Z) : castZ m (z+y) = castZ m z + castZ m y := by
  ext a
  simp [castZ]

theorem cast_sub (m : ℕ) (z y : Z) : castZ m (z-y) = castZ m z - castZ m y := by
  ext a
  simp [castZ]

theorem loc_step (m : ℕ) (t z : Z) (a : Axis) :
    loc m t (z+E a) = loc m t z + delta (a,true) + delta (a,true) ∧
    loc m t (z-E a) = loc m t z - delta (a,true) - delta (a,true) := by
  simp only [loc,cast_add,cast_sub,cast_E]
  constructor <;> abel

theorem cast_zero_iff {z : Z} (hz : ∀ a, |z a| < (4*(m:ℤ)+6)) : castZ m z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext a
    have he : (z a : Period m) = 0 := congrFun h a
    have hv := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv
    specialize hz a
    rw [abs_lt] at hz
    omega
  intro h
  ext a
  simp [castZ,h]

end Routes

end Kondo
