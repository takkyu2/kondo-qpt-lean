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
theorem row0 :
    row 0 money = 80500000 ∧
    row 0 (cost 2) = 111791299147043328000000000000000000000000000000000000000000 ∧
    row 0 (cost 3) = 26429990496052159094759424000000000000000000000000000000000000000000000000000000000000000 ∧
    row 0 (cost 4) = 6248647282491865157213942154657792000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧
    row 0 (cost 5) = 1477321486998839499252850218165334532161536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 := by
  decide +kernel

end Grid

end Kondo
