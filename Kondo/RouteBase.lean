module

public import Kondo.CubeHop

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

abbrev Z := Axis → ℤ
def E (a : Axis) : Z := Pi.single a 1
def start (z : Z) : ℝ := if z = 0 then 1 else 0
def stepOp (q : ℝ) (f : Z → ℝ) (z : Z) :=
  q * f z + ∑ a, (f (z+E a)+f (z-E a))

def W (q : ℝ) : ℕ → Z → ℝ :=
  Nat.rec (motive := fun _ => Z → ℝ) start (fun _ f => stepOp q f)

theorem init (q : ℝ) (z : Z) : W q 0 z = start z := rfl
theorem iter (q : ℝ) (n : ℕ) (z : Z) : W q (n+1) z = stepOp q (W q n) z := rfl

@[simp] theorem E_eq (a : Axis) : E a a = 1 := by simp [E]
@[simp] theorem E_ne {a b : Axis} (h : b ≠ a) : E a b = 0 := by simp [E,h]

theorem pos (hq : 0 ≤ q) (n : ℕ) (z : Z) : 0 ≤ W q n z := by
  induction n generalizing z with
  | zero => rw [init,start]; split <;> norm_num
  | succ n ih =>
    rw [iter,stepOp]
    exact add_nonneg (mul_nonneg hq (ih _)) (sum_nonneg fun _ _ => add_nonneg (ih _) (ih _))

def Inside (m : ℕ) (z : Z) := ∀ a, |z a| ≤ (m:ℤ)

theorem inside_step {z : Z} (h : Inside m z) (a : Axis) :
    Inside (m+1) (z+E a) ∧ Inside (m+1) (z-E a) := by
  constructor <;> intro b <;> specialize h b <;> by_cases he : b=a <;>
    simp only [Pi.add_apply,Pi.sub_apply,E,Pi.single_apply,he,↓reduceIte,abs_le] at h ⊢ <;> omega

theorem inside_zero (m : ℕ) : Inside m 0 := by intro a; simp

end Routes

end Kondo
