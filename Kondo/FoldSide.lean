module

public import Kondo.ParityWall

@[expose] public section

noncomputable section

open Classical Matrix Finset
open scoped Matrix

namespace Kondo

namespace Clifford

open Mirror

variable {V W : Type} [Fintype V] [Fintype W] {l r : W → V}
  (h : Function.Bijective (Sum.elim l r))

def phase (W : Type) [Fintype W] : Op W := tensorOp fun _ => double
def right (t : W → ℝ) : Op W := tensorOp fun i => particle (t i)

theorem phase_t : (phase W)ᵀ = phase W := by simp only [phase,tensorOp_trans,double_t]
theorem right_t (t : W → ℝ) : (right t)ᵀ = right t := by
  simp only [right,tensorOp_trans,particle_t]

theorem phase_inv : phase W * phase W = 1 := by
  simp only [phase,tensorOp_mul,double_sq,tensorOp_one]

variable {t : W → ℝ} (ht : ∀ i, t i*t i = 1)
include ht in
theorem right_inv : right t * right t = 1 := by
  simp only [right,tensorOp_mul,fun i => particle_sq (ht i),tensorOp_one]

theorem double_even : EvenLocal double := by
  simp only [EvenLocal,parityQ,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,double_q]

theorem particle_even (t : ℝ) : EvenLocal (particle t) := by
  simp only [EvenLocal,parityQ,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,
    one_mul,mul_one,particle_q]

theorem allP_phase : phase W * allP W = allP W * phase W := by
  rw [allP,phase,tensorOp_mul,tensorOp_mul]
  exact congrArg tensorOp (funext fun _ => double_even.symm)

def turn : (Config V → ℝ) ≃ₗ[ℝ] Op W where
  toFun v := phase W * raw h v * right t
  invFun X := (raw h).symm (phase W * X * right t)
  left_inv v := by
    simp only [← Matrix.mul_assoc,phase_inv,one_mul]
    rw [Matrix.mul_assoc,right_inv ht,mul_one,LinearEquiv.symm_apply_apply]
  right_inv X := by
    simp only [LinearEquiv.apply_symm_apply,← Matrix.mul_assoc,phase_inv,one_mul]
    rw [Matrix.mul_assoc,right_inv ht,mul_one]
  map_add' a b := by rw [map_add,mul_add,add_mul]
  map_smul' a v := by rw [map_smul,mul_smul_comm,smul_mul_assoc]; rfl

omit [Fintype V] in
theorem turn_eq (v : Config V → ℝ) : turn h ht v = phase W * raw h v * right t := rfl

theorem turn_pair (v w : Config V → ℝ) : pair (turn h ht v) (turn h ht w) = v ⬝ᵥ w := by
  rw [turn_eq,turn_eq,← raw_pair h v w,pair,pair,transpose_mul,transpose_mul,phase_t,
    right_t,trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (right t) (right t),right_inv ht,mul_one,trace_mul_comm _ (phase W)]
  simp only [← Matrix.mul_assoc,phase_inv,one_mul]
  rw [trace_mul_comm]

end Clifford

end Kondo
