module

public import Kondo.RouteLabel
public import Kondo.RouteTest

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

theorem known100 : Known (1,0,0) 8045526 :=
  (known_site (p := (1,0,0)) site100 (by decide))

end Routes

end Kondo
