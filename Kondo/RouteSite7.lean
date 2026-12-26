module

public import Kondo.RouteLabel
public import Kondo.RouteCert7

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

theorem known700 : Known (7,0,0) 2963 :=
  (known_site (p := (7,0,0)) site700 (by decide))

theorem known720 : Known (7,2,0) 1805 :=
  (known_site (p := (7,2,0)) site720 (by decide))

theorem known722 : Known (7,2,2) 1220 :=
  (known_site (p := (7,2,2)) site722 (by decide))

end Routes

end Kondo
