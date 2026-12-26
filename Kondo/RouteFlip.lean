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

def flip (a : Axis) (z : Z) : Z := fun b => if b = a then -z b else z b

@[simp] theorem flip_flip (a : Axis) (z : Z) : flip a (flip a z) = z := by
  funext b
  simp only [flip]
  split <;> simp

@[simp] theorem flip_zero (a : Axis) : flip a 0 = 0 := by ext b; simp [flip]

theorem flip_step (a b : Axis) (z : Z) :
    flip a (z+E b) = flip a z + (if b = a then -E b else E b) ∧
    flip a (z-E b) = flip a z - (if b = a then -E b else E b) := by
  constructor <;> funext i <;> by_cases hi : i=b <;> by_cases ha : i=a <;>
    by_cases hb : b=a <;> simp [flip,E,hi,ha,hb] <;> grind

theorem reflection (a : Axis) (n : ℕ) (z : Z) : W q n (flip a z) = W q n z := by
  induction n generalizing z with
  | zero =>
    have he : flip a z = 0 ↔ z = 0 :=
      ⟨fun h => by simpa using congrArg (flip a) h, fun h => h ▸ flip_zero a⟩
    simp only [init,start,he]
  | succ n ih =>
    rw [iter,iter,stepOp,stepOp,ih]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    obtain ⟨hp,hm⟩ := flip_step a b z
    by_cases hb : b=a
    · simp only [hb,↓reduceIte,sub_neg_eq_add,← sub_eq_add_neg] at hp hm ⊢
      rw [← hp,← hm,ih,ih,add_comm]
    simp only [hb,↓reduceIte] at hp hm
    rw [← hp,← hm,ih,ih]

end Routes

end Kondo
