module

public import Kondo.CoilSpecial
public import Kondo.CoilRatios

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Coil

open Real DOS Reverse Bloch Radial
open scoped ComplexConjugate

variable {N n m p q L : ℕ} [NeZero N] {h s d : ℝ} {u a : ℂ}


def cI (N : ℕ) [NeZero N] (n : ℕ) := (mom N n-3*Reverse.delta N n)/2
def cE (N : ℕ) [NeZero N] (n : ℕ) := 9*cI N (n+1)/(n+1:ℝ)-3*Reverse.delta N n
def cV (N : ℕ) [NeZero N] (n : ℕ) :=
  9*(cI N n-cI N (n+1))+3*Reverse.delta N n-cE N n
def cC (N : ℕ) [NeZero N] (n : ℕ) := 2*cI N n-cV N n
def cW (N : ℕ) [NeZero N] (n : ℕ) := 18*cC N (n+1)/(n+1:ℝ)-cV N n
def cZ (N : ℕ) [NeZero N] (n : ℕ) := 9*cC N (n+1)/(n+1:ℝ)-cE N n

theorem realI (N n : ℕ) [NeZero N] : A N n 1 0 = -↑(cI N n) := by
  have ht := face N n
  rw [anchor,first] at ht
  unfold cI
  push_cast at ht ⊢
  linear_combination ht/2

theorem realE (hn : n+2<N) : B N n 2 0 = -↑(cE N n) := by
  have he := two hn
  rw [first,realI] at he
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold cE
  push_cast at he ⊢
  field_simp
  linear_combination he

theorem realV (hn : n+2<N) : B N n 1 1 = -↑(cV N n) := by
  have he := belt N n
  rw [first,realE hn,realI,realI] at he
  unfold cV
  push_cast at he ⊢
  linear_combination he

theorem realC (hn : n+2<N) : A N n 2 (-1) = ↑(cC N n) := by
  rw [outer,realV hn,realI,cC]
  push_cast
  ring

theorem realW (hn : n+3<N) : B N n 3 (-1) = ↑(cW N n) := by
  have he := three hn
  rw [realV (by omega),realC (by omega)] at he
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold cW
  push_cast
  field_simp
  linear_combination he

theorem realZ (hn : n+3<N) : B N n 2 1 = ↑(cZ N n) := by
  have he := slant (by omega : n+2<N)
  rw [realE (by omega),realC (by omega)] at he
  have hn' : ((n:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold cZ
  push_cast
  field_simp
  linear_combination he

end Coil

end Kondo
