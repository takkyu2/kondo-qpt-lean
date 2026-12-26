module

public import Kondo.RouteRep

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

variable {u : ℕ} {a b c : ℕ → ℕ}

def pair (u : ℕ) (a b c : ℕ → ℕ) (n : ℕ) :=
  (b (n+1)-(u*b n + c n + a n))/4

theorem Rep.two (h1 : Rep u a 0 0 0) (h2 : Rep u b 1 0 0) (h3 : Rep u c 2 0 0) :
    Rep u (pair u a b c) 1 1 0 := by
  intro n
  obtain ⟨_,he⟩ := integer (q:=u) n (v3 1 1 0)
  refine divide (a := b (n+1)) (b := u*b n+c n+a n) (by norm_num)
    (pos (by positivity) _ _) ?_ he
  rw [Nat.cast_ofNat,two_axes,h1 n,h2 n,h2 (n+1),h3 n,Nat.cast_add,Nat.cast_add,Nat.cast_mul]

def triple (u : ℕ) (a b c : ℕ → ℕ) (n : ℕ) :=
  (b (n+1)-(u*b n + 2*(c n + a n)))/2

theorem Rep.three (h1 : Rep u a 1 0 0) (h2 : Rep u b 1 1 0) (h3 : Rep u c 2 1 0) :
    Rep u (triple u a b c) 1 1 1 := by
  intro n
  obtain ⟨_,he⟩ := integer (q:=u) n (v3 1 1 1)
  refine divide (a := b (n+1)) (b := u*b n+2*(c n+a n)) (by norm_num)
    (pos (by positivity) _ _) ?_ he
  rw [Nat.cast_ofNat,three_axes,h1 n,h2 n,h2 (n+1),h3 n]
  push_cast
  rfl

end Routes

end Kondo
