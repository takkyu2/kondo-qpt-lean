module

public import Kondo.RouteOrbit
public import Kondo.RouteSite1
public import Kondo.RouteSite2
public import Kondo.RouteSite3
public import Kondo.RouteSite4
public import Kondo.RouteSite5
public import Kondo.RouteSite6
public import Kondo.RouteSite7
public import Kondo.RouteSite8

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

/-- Distinct positive-axis representatives, in units of 10⁻⁹. -/
def atlas : List Entry := [
  ((2,0,0),322786),
  ((2,2,0),34798),
  ((2,2,2),10197),
  ((4,0,0),12609),
  ((4,2,0),4431),
  ((4,2,2),2273),
  ((4,4,0),1203),
  ((4,4,2),795),
  ((4,4,4),357),
  ((6,0,0),1258),
  ((6,2,0),764),
  ((6,2,2),524),
  ((6,4,0),326),
  ((6,4,2),249),
  ((8,0,0),219),
  ((1,0,0),8045526),
  ((2,1,0),156325),
  ((2,2,1),16187),
  ((3,0,0),265123),
  ((3,2,0),38467),
  ((3,2,2),11495),
  ((4,1,0),5342),
  ((4,2,1),1399),
  ((4,3,0),4789),
  ((4,3,2),2278),
  ((4,4,1),248),
  ((4,4,3),682),
  ((5,0,0),20396),
  ((5,2,0),7775),
  ((5,2,2),3975),
  ((5,4,0),2037),
  ((5,4,2),1299),
  ((5,4,4),536),
  ((6,1,0),307),
  ((6,2,1),143),
  ((6,3,0),677),
  ((6,3,2),427),
  ((6,4,1),43),
  ((6,4,3),175),
  ((6,5,0),491),
  ((7,0,0),2963),
  ((7,2,0),1805),
  ((7,2,2),1220)]

def cells := atlas.flatMap images

theorem atlas_sound : Sound atlas := by
  unfold atlas
  refine Sound.cons known200 ?_
  refine Sound.cons known220 ?_
  refine Sound.cons known222 ?_
  refine Sound.cons known400 ?_
  refine Sound.cons known420 ?_
  refine Sound.cons known422 ?_
  refine Sound.cons known440 ?_
  refine Sound.cons known442 ?_
  refine Sound.cons known444 ?_
  refine Sound.cons known600 ?_
  refine Sound.cons known620 ?_
  refine Sound.cons known622 ?_
  refine Sound.cons known640 ?_
  refine Sound.cons known642 ?_
  refine Sound.cons known800 ?_
  refine Sound.cons known100 ?_
  refine Sound.cons known210 ?_
  refine Sound.cons known221 ?_
  refine Sound.cons known300 ?_
  refine Sound.cons known320 ?_
  refine Sound.cons known322 ?_
  refine Sound.cons known410 ?_
  refine Sound.cons known421 ?_
  refine Sound.cons known430 ?_
  refine Sound.cons known432 ?_
  refine Sound.cons known441 ?_
  refine Sound.cons known443 ?_
  refine Sound.cons known500 ?_
  refine Sound.cons known520 ?_
  refine Sound.cons known522 ?_
  refine Sound.cons known540 ?_
  refine Sound.cons known542 ?_
  refine Sound.cons known544 ?_
  refine Sound.cons known610 ?_
  refine Sound.cons known621 ?_
  refine Sound.cons known630 ?_
  refine Sound.cons known632 ?_
  refine Sound.cons known641 ?_
  refine Sound.cons known643 ?_
  refine Sound.cons known650 ?_
  refine Sound.cons known700 ?_
  refine Sound.cons known720 ?_
  refine Sound.cons known722 ?_
  exact empty_sound

theorem cells_sound : Sound cells := atlas_sound.flat

end Routes

end Kondo
