module

public import Kondo.NoiseOrbit
public import Kondo.MeshModal
public import Kondo.TableIdentity

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Noise

open Kondo.Flow

open Kondo.Wick Gas Real

variable {V : Type} [Fintype V] {J : V → V → ℝ}
  {n : ℕ} {dt T : ℝ}

abbrev Index (V : Type) (n : ℕ) := (Bool × Bool) × V × Fin n

def fiber (E : Levels (oneBody J)) (x : V) (p : Bool × Bool) (a : V → Fin n → ℝ)
    (i : Index V n) : ℝ := if i.1 = p then E.U x i.2.1 * a i.2.1 i.2.2 else 0

theorem fiber_dot (E : Levels (oneBody J)) (x y : V) (p q : Bool × Bool)
    (a b : V → Fin n → ℝ) :
    fiber E x p a ⬝ᵥ fiber E y q b =
      if p = q then ∑ k, E.U x k * E.U y k * (a k ⬝ᵥ b k) else 0 := by
  rw [dotProduct,Fintype.sum_prod_type,sum_eq_single p]
  · by_cases he : p = q
    · subst q
      simp only [fiber,↓reduceIte,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp [fiber,he]
  · intro i _ hi
    simp [fiber,hi]
  simp

theorem fiber_bound (E : Levels (oneBody J)) (x : V) (p : Bool × Bool)
    (a : V → Fin n → ℝ) (h : ∀ k, size (a k) ≤ 1) : size (fiber E x p a) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← dot_sq,fiber_dot,ite_eq_left rfl,one_pow]
  have he := Mesh.orth_rows E x x
  rw [ite_eq_left rfl] at he
  refine le_trans (sum_le_sum fun k _ => ?_) he.le
  rw [dot_sq]
  exact mul_le_of_le_one_right (mul_self_nonneg _) (by simpa using pow_le_pow_left₀ (nonneg _) (h k) 2)

def order (x : Gas.Field (Slot V n)) := 2*(n-x.2.1.1.val) + if x.1 then 0 else 1

def shift (p : Bool) (e : ℝ) := if p then -e else e

def front (E : Levels (oneBody J)) (T dt : ℝ) (x : Gas.Field (Slot V n)) :=
  fiber E x.2.1.2 (x.1,x.2.2) fun k => leftVec dt T (shift x.1 (E.e k)) x.2.1.1

def rear (E : Levels (oneBody J)) (T dt : ℝ) (y : Gas.Field (Slot V n)) :=
  fiber E y.2.1.2 (!y.1,y.2.2) fun k => rightVec dt T (shift (!y.1) (E.e k)) y.2.1.1

end Noise

end Kondo
