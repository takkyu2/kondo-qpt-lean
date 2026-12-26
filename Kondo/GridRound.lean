module

public import Kondo.GridDigit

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

theorem digit_error (hi : i < 16) : |rounded i - c i| ≤ 1/10^7 := by
  have h0 : c 0 = 1 := by simp [c]
  rw [rounded,abs_le]
  interval_cases i
  · rw [show digit 0 = 20000000 by decide +kernel]
    push_cast
    constructor <;> linarith only [h0]
  · rw [show digit 1 = 19238795 by decide +kernel]
    push_cast
    constructor <;> linarith only [first.1,first.2]
  · rw [show digit 2 = 17071068 by decide +kernel]
    push_cast
    constructor <;> linarith only [second.1,second.2]
  · rw [show digit 3 = 13826834 by decide +kernel]
    push_cast
    constructor <;> linarith only [third.1,third.2]
  · rw [show digit 4 = 10000000 by decide +kernel]
    push_cast
    constructor <;> linarith only [fourth]
  · rw [show digit 5 = 6173166 by decide +kernel,show c 5 = -c 3 from flip (i:=3) (by decide)]
    push_cast
    constructor <;> linarith only [third.1,third.2]
  · rw [show digit 6 = 2928932 by decide +kernel,show c 6 = -c 2 from flip (i:=2) (by decide)]
    push_cast
    constructor <;> linarith only [second.1,second.2]
  · rw [show digit 7 = 761205 by decide +kernel,show c 7 = -c 1 from flip (i:=1) (by decide)]
    push_cast
    constructor <;> linarith only [first.1,first.2]
  · rw [show digit 8 = 0 by decide +kernel,show c 8 = -c 0 from flip (i:=0) (by decide)]
    push_cast
    constructor <;> linarith only [h0]
  · rw [show digit 9 = 761205 by decide +kernel,show c 9 = c 7 from turn (i:=7) (by decide),show c 7 = -c 1 from flip (i:=1) (by decide)]
    push_cast
    constructor <;> linarith only [first.1,first.2]
  · rw [show digit 10 = 2928932 by decide +kernel,show c 10 = c 6 from turn (i:=6) (by decide),show c 6 = -c 2 from flip (i:=2) (by decide)]
    push_cast
    constructor <;> linarith only [second.1,second.2]
  · rw [show digit 11 = 6173166 by decide +kernel,show c 11 = c 5 from turn (i:=5) (by decide),show c 5 = -c 3 from flip (i:=3) (by decide)]
    push_cast
    constructor <;> linarith only [third.1,third.2]
  · rw [show digit 12 = 10000000 by decide +kernel,show c 12 = c 4 from turn (i:=4) (by decide)]
    push_cast
    constructor <;> linarith only [fourth]
  · rw [show digit 13 = 13826834 by decide +kernel,show c 13 = c 3 from turn (i:=3) (by decide)]
    push_cast
    constructor <;> linarith only [third.1,third.2]
  · rw [show digit 14 = 17071068 by decide +kernel,show c 14 = c 2 from turn (i:=2) (by decide)]
    push_cast
    constructor <;> linarith only [second.1,second.2]
  · rw [show digit 15 = 19238795 by decide +kernel,show c 15 = c 1 from turn (i:=1) (by decide)]
    push_cast
    constructor <;> linarith only [first.1,first.2]

theorem approx (i j : ℕ) : |rounded (i*j) - cosN (i : ZMod 16) j| ≤ 1/10^7 := by
  have h := digit_error (Nat.mod_lt (i*j) (by decide : 0 < 16))
  rw [rounded,digit_mod,c,ZMod.natCast_mod,Nat.cast_mul] at h
  exact h

end Grid

end Kondo
