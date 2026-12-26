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
theorem row1 :
    row 1 money = 251174134 ∧
    row 1 (cost 2) = 2588244986170846936252514443258848919904144736243655259455488 ∧
    row 1 (cost 3) = 581325193092806007746634361414423459147375608330237296571961489998104355213515896576278528 ∧
    row 1 (cost 4) = 131115248306591697901943687830273348217234064633417797606916725587841313117459597262325399299900528706565746803781664768 ∧
    row 1 (cost 5) = 29689796866679224573468744274726054463599958341697899392920548867541599850873090126221940052258090856221212604330514812159794776213972636964338270208 := by
  decide +kernel

end Grid

end Kondo
