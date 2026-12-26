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

theorem divide {a b d : ℕ} {x : ℝ} (hd : 0 < d) (hx : 0 ≤ x)
    (he : (d:ℝ)*x = (a:ℝ)-b) {y : ℕ} (hy : x = y) :
    x = ((↑((a-b)/d)):ℝ) := by
  have hu : b ≤ a := by
    have hh : (b:ℝ) ≤ a := by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hx]
    exact_mod_cast hh
  have hv : d*y = a-b := by
    have hh : (d:ℝ)*y = ((a-b:ℕ):ℝ) := by rw [← hy,he,Nat.cast_sub hu]
    exact_mod_cast hh
  rw [← hv,Nat.mul_div_cancel_left _ hd,hy]

def stepNat (q : ℕ) (f : Z → ℕ) (z : Z) :=
  q * f z + ∑ a, (f (z+E a)+f (z-E a))

theorem integer {q : ℕ} (n : ℕ) (z : Z) : ∃ y : ℕ, W q n z = (y:ℝ) := by
  induction n generalizing z with
  | zero =>
    rw [init,start]
    split
    · exact ⟨1,by norm_num⟩
    exact ⟨0,by norm_num⟩
  | succ n ih =>
    choose f hf using ih
    refine ⟨stepNat q f z,?_⟩
    simp only [iter,stepOp,hf,stepNat,Nat.cast_add,Nat.cast_mul,Nat.cast_sum]

end Routes

end Kondo
