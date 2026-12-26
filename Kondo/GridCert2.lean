module

public import Kondo.GridMoney

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Grid

open Kondo.Cubic DOS Real
open scoped ComplexConjugate

variable {m n i j l N : ℕ} {x y z a b d : ℝ}

set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem row2 :
    row 2 money = 346712058 ∧
    row 2 (cost 2) = 8202960701143203013099403044600695423360860033326740248985600 ∧
    row 2 (cost 3) = 1755886204300771785050793414656309070580235278498476860848703089515841872507179391516672000 ∧
    row 2 (cost 4) = 384758116513993430939257897446388932833841292913254263948905105094592216208844551304246555030133800148665495076208640000 ∧
    row 2 (cost 5) = 85889447154516855794916271573607655266876816836992408337596279147944444798735142583562400828039637868535725922764318813517755312040438070561996800000 := by
  decide +kernel

end Grid

end Kondo
