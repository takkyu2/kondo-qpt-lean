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

def perm (σ : Equiv.Perm Axis) (z : Z) : Z := fun a => z (σ.symm a)

theorem perm_eq (σ : Equiv.Perm Axis) (z : Z) : perm σ z = 0 ↔ z = 0 := by
  constructor
  · intro h
    funext a
    simpa [perm] using congrFun h (σ a)
  intro h
  subst z
  rfl

theorem perm_E (σ : Equiv.Perm Axis) (a : Axis) : perm σ (E a) = E (σ a) := by
  ext b
  simp [perm,E,Pi.single_apply,σ.symm_apply_eq]

theorem perm_count (σ : Equiv.Perm Axis) (n : ℕ) (z : Z) : W q n (perm σ z) = W q n z := by
  induction n generalizing z with
  | zero => simp only [init,start,perm_eq]
  | succ n ih =>
    rw [iter,iter,stepOp,stepOp,ih]
    congr 1
    rw [← Equiv.sum_comp σ (fun b => W q n (perm σ z+E b)+W q n (perm σ z-E b))]
    refine sum_congr rfl fun a _ => ?_
    rw [← perm_E,← ih (z+E a),← ih (z-E a)]
    rfl

end Routes

end Kondo
