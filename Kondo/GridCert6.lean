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
theorem row6 :
    row 6 money = 883791230 ∧
    row 6 (cost 2) = 50731779028567585683839099423768852484652372284360297440870400 ∧
    row 6 (cost 3) = 11388806072684685051104608432041698072424822157212588749635710767185815547297918592483328000 ∧
    row 6 (cost 4) = 2721367935924534662218712637815663428913836191681753986367814171787668783845345484431901790790982332141556293445877760000 ∧
    row 6 (cost 5) = 638945001259695145582080550891270883101600694667771806215638375348617634142739562605051161270232889320551917142368976095014477088171103945438003200000 := by
  decide +kernel

end Grid

end Kondo
