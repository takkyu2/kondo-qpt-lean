module

public import Kondo.RouteComponents
public import Kondo.RouteEstimate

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

variable {z : Z}
def even (l : ℕ) (z : Z) (s : ℝ) := portion s 0 (fun j y => s * W 0 j y) l z
def odd (l : ℕ) (a : Axis) (z : Z) (s : ℝ) := portion s 1 (fun j => X j a) l z

theorem even_bound (hs : 0 < s) (hn : n+r ≤ m) (hn' : 1 ≤ n) (hz : Inside r z)
    (hl : l ≤ n) :
    even l z s ^ 2 ≤ 16 ∧
    even l z s ^ 2 ≤ CWalk.pole (loc m 0 z) s + (84/n)/s^2 := by
  have he : Evolves 0 (fun j y => s*W 0 j y) := by
    intro i y
    dsimp only
    rw [iter,stepOp,stepOp]
    simp only [zero_mul,zero_add,Finset.mul_sum,mul_add]
  exact estimate hs le_rfl zero_le_one he imag_le (fun _ hy => imag_eq hs hy)
    hn hn' hz (fun i => mul_nonneg hs.le (pos le_rfl _ _)) hl

theorem odd_bound (hs : 0 < s) (hn : n+r ≤ m) (hn' : 1 ≤ n) (hz : Inside r z)
    (hl : l ≤ n) {a : Axis} (ha : 0 ≤ z a) :
    odd l a z s ^ 2 ≤ 16 ∧
    odd l a z s ^ 2 ≤ CWalk.pole (loc m (E a) z) s + (84/n)/s^2 :=
  estimate (h := fun i => X i a) hs zero_le_one le_rfl (fun i y => X_next i a y) real_le
    (fun _ hy => real_eq hs hy a) hn hn' hz (fun i => X_pos i ha) hl

end Routes

end Kondo
