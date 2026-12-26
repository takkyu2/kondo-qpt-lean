module

public import Kondo.MeshTime

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Mesh

open Kondo.Flow

variable {n : ℕ} {dt T e β s : ℝ} {i j : Fin n}

def decay (dt e : ℝ) := Real.exp (-(dt*e))

def slope (dt e : ℝ) := (1-decay dt e)/dt

/-- The covariance with the time increment included. At ties the
ordered product has the creation operator on the left. -/
def line (n : ℕ) (dt T e : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => dt * Real.exp (((j.val:ℝ)*dt - i.val*dt) * e) *
    (if j.val < i.val then fermi T (-e) else -fermi T e)

theorem fermi_exp (ht : 0 < T) (e : ℝ) :
    Real.exp ((1/T)*e) * fermi T e = fermi T (-e) := by
  rw [fermi_reflect,fermi,ite_eq_right ht.ne',div_mul_eq_mul_div,one_mul]
  have h := Real.exp_pos (e/T)
  field_simp
  ring

theorem next_inner (dt T e : ℝ) (hi : i.val+1 ≠ n) (j : Fin n) :
    wrap i * line n dt T e (finRotate n i) j =
    decay dt e * line n dt T e i j + (if i=j then dt*decay dt e else 0) := by
  have he : Real.exp (((j.val:ℝ)*dt-((i.val+1:ℕ):ℝ)*dt)*e) =
      decay dt e * Real.exp (((j.val:ℝ)*dt-i.val*dt)*e) := by
    rw [decay,← Real.exp_add]
    push_cast
    congr 1
    ring
  simp only [line,of_apply,wrap,next_val,ite_eq_right hi,he]
  by_cases h : i=j
  · subst j
    simp [fermi_reflect]
    ring
  have e' : j.val < i.val+1 ↔ j.val < i.val := by omega
  simp only [ite_eq_right h,e']
  ring

theorem next_wrap (ht : 0 < T) (hn : (n:ℝ)*dt = 1/T) (e : ℝ)
    (hi : i.val+1 = n) (j : Fin n) :
    wrap i * line n dt T e (finRotate n i) j =
    decay dt e * line n dt T e i j + (if i=j then dt*decay dt e else 0) := by
  have hi' : (i.val:ℝ)*dt+dt = 1/T := by
    rw [← hn,← congrArg (Nat.cast (R:=ℝ)) hi]
    push_cast
    ring
  have he : Real.exp ((j.val:ℝ)*dt*e) =
      decay dt e * Real.exp (((j.val:ℝ)*dt-i.val*dt)*e) * Real.exp ((1/T)*e) := by
    rw [decay,← Real.exp_add,← Real.exp_add,← hi']
    congr 1
    ring
  simp only [line,of_apply,wrap,next_val,ite_eq_left hi,Nat.cast_zero,zero_mul,sub_zero,
    Nat.not_lt_zero,↓reduceIte,he,mul_neg,neg_one_mul,neg_neg]
  by_cases h : i=j
  · subst j
    simp only [lt_self_iff_false,↓reduceIte,sub_self,zero_mul,Real.exp_zero]
    rw [mul_assoc dt, mul_assoc _ (Real.exp (1/T*e)),fermi_exp ht,fermi_reflect]
    ring
  rw [ite_eq_left (show j.val < i.val by omega),ite_eq_right h,← fermi_exp ht e]
  ring

end Mesh

end Kondo
