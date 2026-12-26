module

public import Kondo.CWalkCount

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace CWalk

open DOS Real Reverse MeasureTheory Set
open scoped ComplexConjugate

variable {m n l i j r N : ℕ} {s d g : ℝ}

def code (n : ℕ) := closed n * cb (2*n)

set_option maxRecDepth 6000 in
theorem prefix_cert :
    1115069 * 576^320 ≤ Reverse.weighted code 576 320 * 1000000 ∧
    Reverse.weighted code 576 320 * 1000000 ≤ 1115070 * 576^320 := by decide +kernel

end CWalk

end Kondo
