module

public import Kondo.RouteLabel
public import Kondo.RouteCert6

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

theorem known600 : Known (6,0,0) 1258 :=
  (known_site (p := (6,0,0)) site600 (by decide))

theorem known620 : Known (6,2,0) 764 :=
  (known_site (p := (6,2,0)) site620 (by decide))

theorem known622 : Known (6,2,2) 524 :=
  (known_site (p := (6,2,2)) site622 (by decide))

theorem known640 : Known (6,4,0) 326 :=
  (known_site (p := (6,4,0)) site640 (by decide))

theorem known642 : Known (6,4,2) 249 :=
  (known_site (p := (6,4,2)) site642 (by decide))

theorem known610 : Known (6,1,0) 307 :=
  Known.swap (known_site (p := (1,6,0)) site610 (by decide))

theorem known621 : Known (6,2,1) 143 :=
  Known.tail (Known.swap (known_site (p := (1,6,2)) site621 (by decide)))

theorem known630 : Known (6,3,0) 677 :=
  Known.swap (known_site (p := (3,6,0)) site630 (by decide))

theorem known632 : Known (6,3,2) 427 :=
  Known.swap (known_site (p := (3,6,2)) site632 (by decide))

theorem known641 : Known (6,4,1) 43 :=
  Known.tail (Known.swap (known_site (p := (1,6,4)) site641 (by decide)))

theorem known643 : Known (6,4,3) 175 :=
  Known.tail (Known.swap (known_site (p := (3,6,4)) site643 (by decide)))

theorem known650 : Known (6,5,0) 491 :=
  Known.swap (known_site (p := (5,6,0)) site650 (by decide))

end Routes

end Kondo
