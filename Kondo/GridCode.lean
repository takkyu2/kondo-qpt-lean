module

public import Kondo.GridRound
public import Kondo.GridData

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

open Routes
attribute [local irreducible] atoms table cells

def prod3 (x y z : ℕ) :=
  (x*y+(20000000-x)*(20000000-y))*z + (x*(20000000-y)+(20000000-x)*y)*(20000000-z)

def item (i j l : ℕ) (e : Entry) :=
  faces e.1 * e.2 *
    prod3 (digit (i*e.1.1)) (digit (j*e.1.2.1)) (digit (l*e.1.2.2))

def code (i j l : ℕ) := (cells.map (item i j l)).sum
def unit : ℕ := 4 * (10^7)^3 * 59105652

theorem digit_le (i : ℕ) : digit i ≤ 20000000 := by
  rw [← digit_mod]
  exact digit_table (Nat.mod_lt i (by decide))

theorem prod3_eq (i j l : ℕ) :
    (prod3 (digit i) (digit j) (digit l):ℝ) =
      4 * (10^7)^3 * (1 + rounded i * rounded j * rounded l) := by
  simp only [prod3,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (digit_le _),
    Nat.cast_ofNat,rounded]
  ring

theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

end Grid

end Kondo
