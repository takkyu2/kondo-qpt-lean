module

public import Kondo.WaveBill

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Gull

open Real

variable {h l n m k i j z : ℕ} {a b c d p r t w x y u v : ℝ}

/-- Coordinates in units of 10⁻⁸. Powers are rounded down after each block. -/
def S : ℕ := 100000000
def Q := S^2
def V := 100000*S^3
def H := 13*S

def boost (t n : ℕ) := t^n*Q/Q^n

def weights (t : ℕ) :=
  113*boost t 10+216*boost (boost t 5) 25+210*boost (boost t 16) 32+
  535*boost (boost (boost t 15) 9) 10+1160*boost (boost (boost t 18) 16) 16+
  17400*boost (boost (boost t 18) 32) 32

def major (p : ℕ) := 8155*S^3+53280*p*Q+107600*p^2*S+62000*p^3
def minor (p z : ℕ) := (16430*S+16370*p)*Q+1000*S*weights (Q-z^2)
def budget (x y : ℕ) := 4*x*y+(x-y)^2

def fit (h z : ℕ) : Prop :=
  100*h*S^3+73*z^4 ≤ 128*z^2*Q ∨
    (1000*h ≤ 155*S ∧ 5*z ≤ 2*S ∧ 100*h*(S+z)+29*z^2 ≤ 69*S*z)

def rate (l : ℕ) := if S ≤ 100*l then 2600 else 3375
def payable (l v : ℕ) : Prop :=
  889*V^2 ≤ v ∨
    1000000*V^2*(H-10*l)^2+rate l*(H-10*l)*H*v ≤ 169*S*l*1000000*v

def cell (l h z : ℕ) : Prop :=
  l ≤ h ∧ 4*h ≤ S ∧ S ≤ 20000*z ∧ z ≤ S ∧ fit h z ∧
    payable l (budget (major (S-h)) (minor (S-h) z))

instance (h z : ℕ) : Decidable (fit h z) := by unfold fit; infer_instance
instance (l v : ℕ) : Decidable (payable l v) := by unfold payable; infer_instance
instance (l h z : ℕ) : Decidable (cell l h z) := by unfold cell; infer_instance

def chart (u : ℕ) : List (ℕ × ℕ) → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun l => decide (l=u))
    (fun p _ next l => decide (cell l p.1 p.2) && next p.1)

end Gull

end Kondo
