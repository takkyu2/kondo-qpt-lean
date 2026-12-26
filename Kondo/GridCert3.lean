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
theorem row3 :
    row 3 money = 460313180 ∧
    row 3 (cost 2) = 15427012428689972148767557247759004390091039055284369065246720 ∧
    row 3 (cost 3) = 3297960253143025373387520082129296696944980329985527090984546766409691119056846506147446784 ∧
    row 3 (cost 4) = 736255181993290072462639893914833179757511585892011179461733039789706486219478919500124003999328441335292392100987928576 ∧
    row 3 (cost 5) = 168488128432089874138499393902124260762092432218514718219521333659324978058544796172010182327255602586908010952447394408918977887473868148559862300672 := by
  decide +kernel

end Grid

end Kondo
