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
theorem row7 :
    row 7 money = 1060708620 ∧
    row 7 (cost 2) = 72030896129702673641769652783448356894003339987882767827337216 ∧
    row 7 (cost 3) = 14962360820943141298700562494053886211612554322762415584535279741202932399413740676612882432 ∧
    row 7 (cost 4) = 3765507867762674905802935855327513450812769276987099597244501035512229663062388369962863874605820888891146056580670160896 ∧
    row 7 (cost 5) = 858897613314796427425589724919694783086850611633486819775955391282288714462832755100577192983441130959778629192043709754865333219761085975715268001792 := by
  decide +kernel

end Grid

end Kondo
