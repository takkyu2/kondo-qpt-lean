module

public import Kondo.Flatten
public import Kondo.Spin

@[expose] public section

noncomputable section

open Classical Matrix Finset

namespace Kondo

namespace Fold

variable {V : Type} [Fintype V] {o : V → ℕ} {η : V → ℝ} {J : V → V → ℝ}
    {g u d : ℝ} {i j : V} {v : Config V → ℝ}

section Atom

variable (s a b : Bool) (F : Orb → ℝ)

theorem entry_E (x y z : Orb) :
    (∑ w, E x y z w * F w) = if z = x then F y else 0 := by
  by_cases h : z = x
  · simp [E,Matrix.single_apply,h]
  · simp [E,h,Ne.symm h]

theorem ann_up :
    (∑ w, lower false (basis s a b) w * F w) =
      if a then 0 else F (basis s (!a) b) := by
  simp only [lower,Matrix.add_apply,add_mul,sum_add_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> simp +decide [basis]

theorem ann_dn :
    (∑ w, lower true (basis s a b) w * F w) =
      if b then sig a * F (basis s a (!b)) else 0 := by
  simp only [lower,Matrix.add_apply,Matrix.sub_apply,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> simp +decide [basis,sig]

theorem flip_up :
    (∑ w, raiseS (basis s a b) w * F w) =
      if s then F (basis (!s) a b) else 0 := by
  simp only [raiseS,Matrix.add_apply,add_mul,sum_add_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> simp +decide [basis]

theorem flip_down :
    (∑ w, raiseSᵀ (basis s a b) w * F w) =
      if s then 0 else F (basis (!s) a b) := by
  simp only [raiseS,transpose_add,E_trans,Matrix.add_apply,add_mul,sum_add_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> simp +decide [basis]

def num (a : Bool) : ℝ := if a then 1 else 0
def zval (a : Bool) := num a - 1/2

theorem bits_z :
    (∑ w, locZ (basis s a b) w * F w) = zval s * F (basis s a b) := by
  simp +decide only [locZ,raiseS,transpose_add,E_trans,add_mul,mul_add,E_mul,↓reduceIte,
    add_zero,zero_add]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,add_mul,
    sub_mul,mul_assoc,← Finset.mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> norm_num [basis,zval,num]

theorem bits_q :
    (∑ w, charge (basis s a b) w * F w) = (num a-num b) * F (basis s a b) := by
  simp only [charge,Matrix.add_apply,Matrix.sub_apply,add_mul,sub_mul,
    sum_add_distrib,sum_sub_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> simp +decide [basis,num]

theorem bits_el :
    (∑ w, elZ (basis s a b) w * F w) =
      ((num a+num b-1)/2)*F (basis s a b) := by
  simp +decide only [elZ,lower,transpose_add,transpose_sub,E_trans,add_mul,mul_add,
    sub_mul,mul_sub,E_mul,↓reduceIte,add_zero,zero_add,sub_zero]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply,
    add_mul,sub_mul,mul_assoc,← Finset.mul_sum]
  simp only [sum_sub_distrib,sum_add_distrib,entry_E]
  cases s <;> cases a <;> cases b <;> norm_num [basis,num]

end Atom

end Fold
end Kondo
