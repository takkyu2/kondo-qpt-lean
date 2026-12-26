module

public import Kondo.RouteLabel
public import Kondo.RouteCert8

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

theorem known800 : Known (8,0,0) 219 :=
  (known_site (p := (8,0,0)) site800 (by decide))

end Routes

end Kondo
