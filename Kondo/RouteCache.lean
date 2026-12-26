module

public import Kondo.RouteWeights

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

def agree (a b : ℕ → ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n p => p && (a n == b n))

theorem agree_succ (a b : ℕ → ℕ) (n : ℕ) :
    agree a b (n+1) = (agree a b n && (a n == b n)) := rfl

theorem agree_at {a b : ℕ → ℕ} (he : agree a b n) (hi : i < n) : a i = b i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [agree_succ,Bool.and_eq_true,beq_iff_eq] at he
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|h
    · exact ih he.1 h
    exact h ▸ he.2

def read (digits i : ℕ) : ℕ := (digits >>> (320*i)) % (2^320)
def cached (digits l : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < l then read digits i else a i

theorem cached_eq {digits : ℕ} {a : ℕ → ℕ} (he : agree (read digits) a l) :
    cached digits l a = a := by
  ext i
  rw [cached]
  split
  · exact agree_at he (by assumption)
  rfl

end Routes

end Kondo
