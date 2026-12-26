module

public import Kondo.RouteSmall
public import Kondo.RouteDiv
public import Kondo.RouteStart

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

def Rep (q : ℕ) (b : ℕ → ℕ) (i j k : ℤ) := ∀ n, W q n (v3 i j k) = (b n : ℝ)

variable {u : ℕ} {f t a b : ℕ → ℕ} {x y z : ℤ}

theorem base_rep : Rep 0 base 0 0 0 := by
  intro n
  rw [three_zero,Nat.cast_zero,origin]

theorem lazy_rep : Rep 1 lazyBase 0 0 0 := by
  intro n
  rw [three_zero,Nat.cast_one,origin_lazy]

theorem Rep.first (hh : Rep u b x y z) : Rep u b y x z := by
  intro n
  rw [swap_first,hh n]

theorem Rep.last (hh : Rep u b x y z) : Rep u b x z y := by
  intro n
  rw [swap_last,hh n]

def stretch (a b : ℕ → ℕ) (i : ℕ) (n : ℕ) :=
  ((n+1)*a n - i*b (n+1))/(n+1)

theorem Rep.up (h1 : Rep u a (i-1:ℤ) y z) (h2 : Rep u b i y z) :
    Rep u (stretch a b i) (i+1:ℤ) y z := by
  intro n
  obtain ⟨_,he⟩ := integer (q:=u) n (v3 (i+1) y z)
  refine divide (a := (n+1)*a n) (b := i*b (n+1)) (by positivity)
    (pos (by positivity) _ _) ?_ he
  rw [Nat.cast_add,Nat.cast_one,raise,h1 n,h2 (n+1),Int.cast_natCast,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul]

def single (u : ℕ) (a : ℕ → ℕ) (n : ℕ) := (a (n+1)-u*a n)/6

theorem Rep.one (h1 : Rep u a 0 0 0) : Rep u (single u a) 1 0 0 := by
  intro n
  obtain ⟨_,he⟩ := integer (q:=u) n (v3 1 0 0)
  refine divide (a := a (n+1)) (b := u*a n) (by norm_num) (pos (by positivity) _ _) ?_ he
  rw [three_unit,once,← three_zero,h1 n,h1 (n+1),Nat.cast_mul,Nat.cast_ofNat]
  ring

end Routes

end Kondo
