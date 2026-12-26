module

public import Kondo.CWalkSize
public import Kondo.CubicFilter

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Kondo.Cubic Real Reverse
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

theorem Size.infrared {T a : ℝ} (h : Size m (g/20))
    (hg : 0 < g) (hl : g ≤ 1/2^62) (ht : 0 < T) (ht' : T ≤ g^2/160) (ha : Cell T a) :
    let t := magnet (Cubic.box m g T)
    (∑ k, low screen (g/20) a k * t k) ≤ t 0 + 0.000575*(Fintype.card (Cube m):ℝ) :=
  Cubic.infrared h.box hg hl ht ht' ha (by linarith only [h.mass.1])

end CWalk

end Kondo
