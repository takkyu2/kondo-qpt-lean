module

public import Kondo.RouteLabel
public import Kondo.RouteCert5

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

theorem known500 : Known (5,0,0) 20396 :=
  (known_site (p := (5,0,0)) site500 (by decide))

theorem known520 : Known (5,2,0) 7775 :=
  (known_site (p := (5,2,0)) site520 (by decide))

theorem known522 : Known (5,2,2) 3975 :=
  (known_site (p := (5,2,2)) site522 (by decide))

theorem known540 : Known (5,4,0) 2037 :=
  (known_site (p := (5,4,0)) site540 (by decide))

theorem known542 : Known (5,4,2) 1299 :=
  (known_site (p := (5,4,2)) site542 (by decide))

theorem known544 : Known (5,4,4) 536 :=
  (known_site (p := (5,4,4)) site544 (by decide))

end Routes

end Kondo
