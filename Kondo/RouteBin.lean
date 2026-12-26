module

public import Kondo.CWalkCount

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

def comb (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun i x => x*(n-i)/(i+1))

theorem comb_next (n i : ℕ) : comb n (i+1) = comb n i * (n-i)/(i+1) := rfl

theorem comb_eq (n i : ℕ) : comb n i = n.choose i := by
  induction i with
  | zero => rw [Nat.choose_zero_right]; rfl
  | succ i ih =>
    rw [comb_next,ih,← Nat.choose_succ_right_eq,Nat.mul_div_cancel _ (by positivity)]

def base (n : ℕ) : ℕ := if n % 2 = 0 then CWalk.closed (n/2) else 0
def lazyBase (n : ℕ) := Reverse.addUp (fun j => comb n j * base j) (n+1)

theorem base_even (i : ℕ) : base (2*i) = CWalk.closed i := by simp [base]
theorem base_odd (i : ℕ) : base (2*i+1) = 0 := by simp [base,Nat.add_mod]

end Routes

end Kondo
