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
theorem row5 :
    row 5 money = 728287274 ∧
    row 5 (cost 2) = 35332343966881062483342860074483631904260979168101261629194240 ∧
    row 5 (cost 3) = 8071327135926049445647734207243017003492143525123612080357886250984277332814798936663392256 ∧
    row 5 (cost 4) = 1891816376542312334620674316157723983545966058473188338204410199218818595964578680887499641823400063711337123762680102912 ∧
    row 5 (cost 5) = 445619677073255652347165483996274412444149638651831811436859444205473871890765297210722569759164314231948009052545516578816307965918263152360531427328 := by
  decide +kernel

end Grid

end Kondo
