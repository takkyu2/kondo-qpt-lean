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
theorem row8 :
    row 8 money = 608298218 ∧
    row 8 (cost 2) = 45960190793685105091076067964414748039017109913600000000000000 ∧
    row 8 (cost 3) = 8818768513884860560754071081644322871566209846633222592486440960000000000000000000000000000 ∧
    row 8 (cost 4) = 2361272635386277883569847616562969418613609388847462257963550488579537407408017199392347914240000000000000000000000000000 ∧
    row 8 (cost 5) = 515483819809919298030859605019629841741758292017042431406967218775133518419256035360703680443683120186290654412800000000000000000000000000000000000000 := by
  decide +kernel

end Grid

end Kondo
