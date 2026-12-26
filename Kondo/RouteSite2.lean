module

public import Kondo.RouteLabel
public import Kondo.RouteCert2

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

theorem known200 : Known (2,0,0) 322786 :=
  (known_site (p := (2,0,0)) site200 (by decide))

theorem known220 : Known (2,2,0) 34798 :=
  (known_site (p := (2,2,0)) site220 (by decide))

theorem known222 : Known (2,2,2) 10197 :=
  (known_site (p := (2,2,2)) site222 (by decide))

theorem known210 : Known (2,1,0) 156325 :=
  Known.swap (known_site (p := (1,2,0)) site210 (by decide))

theorem known221 : Known (2,2,1) 16187 :=
  Known.tail (Known.swap (known_site (p := (1,2,2)) site221 (by decide)))

end Routes

end Kondo
