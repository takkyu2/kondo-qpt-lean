module

public import Kondo.RouteLabel
public import Kondo.RouteCert3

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

theorem known300 : Known (3,0,0) 265123 :=
  (known_site (p := (3,0,0)) site300 (by decide))

theorem known320 : Known (3,2,0) 38467 :=
  (known_site (p := (3,2,0)) site320 (by decide))

theorem known322 : Known (3,2,2) 11495 :=
  (known_site (p := (3,2,2)) site322 (by decide))

end Routes

end Kondo
