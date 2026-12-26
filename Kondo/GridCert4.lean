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
theorem row4 :
    row 4 money = 587482336 ∧
    row 4 (cost 2) = 24127943166523543143577111063915440012085120204800000000000000 ∧
    row 4 (cost 3) = 5349594303936957418344197741525875953346620176937567688304579051520000000000000000000000000 ∧
    row 4 (cost 4) = 1231778194525067316895391152149356473357694572283498270821818773222608744769949759798635397120000000000000000000000000000 ∧
    row 4 (cost 5) = 287920787678610965794978723513377289298170449777972302626970992418323546863306682876891999717613197159940751360000000000000000000000000000000000000000 := by
  decide +kernel

end Grid

end Kondo
