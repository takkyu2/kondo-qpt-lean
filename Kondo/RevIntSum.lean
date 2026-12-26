module

public import Kondo.RevExact
public import Kondo.RevCentral

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reverse

open Real Trinomial

variable {n k m i j : ℕ} {x y z : ℝ}

open DOS
variable {N : ℕ} [NeZero N]

def addUp (f : ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun j a => a + f j)

theorem addUp_zero (f : ℕ → ℕ) : addUp f 0 = 0 := rfl
theorem addUp_succ (f : ℕ → ℕ) (j : ℕ) : addUp f (j+1) = addUp f j + f j := rfl

def weighted (b : ℕ → ℕ) (scale : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun n a => scale*a + scale*b n)

theorem weighted_zero (b : ℕ → ℕ) (a : ℕ) : weighted b a 0 = 0 := rfl
theorem weighted_succ (b : ℕ → ℕ) (a n : ℕ) : weighted b a (n+1) = a*weighted b a n+a*b n := rfl

def pairSum (b : ℕ → ℕ) (n : ℕ) :=
  addUp (fun i => b i * b (n-i)) (n+1)

def evenInt (n : ℕ) := pairSum digit n * (cb n/(n+1))
def edgeDigit (n : ℕ) := 9*digit n - digit (n+1)
def oddInt (n : ℕ) := pairSum edgeDigit n * cb (n+1)

theorem addUp_sum (f : ℕ → ℕ) (n : ℕ) : addUp f n = ∑ k ∈ range n, f k := by
  induction n with
  | zero => simp [addUp_zero]
  | succ n ih => rw [addUp_succ,sum_range_succ,ih]

theorem weighted_sum (b : ℕ → ℕ) {a : ℕ} (ha : 0 < a) (n : ℕ) :
    weighted b a n / (a:ℝ)^n = ∑ k ∈ range n, b k/(a:ℝ)^k := by
  induction n with
  | zero => simp [weighted_zero]
  | succ n ih =>
    rw [weighted_succ,sum_range_succ,← ih,pow_succ]
    push_cast
    field_simp

end Reverse

end Kondo
