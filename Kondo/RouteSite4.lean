module

public import Kondo.RouteLabel
public import Kondo.RouteCert4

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

theorem known400 : Known (4,0,0) 12609 :=
  (known_site (p := (4,0,0)) site400 (by decide))

theorem known420 : Known (4,2,0) 4431 :=
  (known_site (p := (4,2,0)) site420 (by decide))

theorem known422 : Known (4,2,2) 2273 :=
  (known_site (p := (4,2,2)) site422 (by decide))

theorem known440 : Known (4,4,0) 1203 :=
  (known_site (p := (4,4,0)) site440 (by decide))

theorem known442 : Known (4,4,2) 795 :=
  (known_site (p := (4,4,2)) site442 (by decide))

theorem known444 : Known (4,4,4) 357 :=
  (known_site (p := (4,4,4)) site444 (by decide))

theorem known410 : Known (4,1,0) 5342 :=
  Known.swap (known_site (p := (1,4,0)) site410 (by decide))

theorem known421 : Known (4,2,1) 1399 :=
  Known.tail (Known.swap (known_site (p := (1,4,2)) site421 (by decide)))

theorem known430 : Known (4,3,0) 4789 :=
  Known.swap (known_site (p := (3,4,0)) site430 (by decide))

theorem known432 : Known (4,3,2) 2278 :=
  Known.swap (known_site (p := (3,4,2)) site432 (by decide))

theorem known441 : Known (4,4,1) 248 :=
  Known.tail (Known.swap (known_site (p := (1,4,4)) site441 (by decide)))

theorem known443 : Known (4,4,3) 682 :=
  Known.tail (Known.swap (known_site (p := (3,4,4)) site443 (by decide)))

end Routes

end Kondo
