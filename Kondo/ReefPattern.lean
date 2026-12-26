module

public import Kondo.ReefPhase
public import Kondo.ReefSpots

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Reef

open Real DOS Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}


open Reverse Axis
variable {L : ℕ} {d : ℝ}

def pattern (l : List Spot) (x y : ℂ) :=
  (l.map fun s => (s.1:ℂ)*(x^s.2.1*y^s.2.2)).sum

theorem int_root (k : ZMod N) (i : ℤ) :
    root (k*(i:ZMod N)) = (root k)^i := by
  cases i with
  | ofNat n => simp [Trinomial.root_pow]
  | negSucc n =>
    rw [zpow_negSucc,Trinomial.root_pow,← invert (root_norm _),← root_neg]
    congr 1
    push_cast
    ring

theorem signal (k : Torus N) (s : Spot) :
    Bloch.phase k (site N s) = root k.1 ^ s.2.1 * root k.2 ^ s.2.2 := by
  simp only [Bloch.phase,site,int_root]

end Reef

end Kondo
