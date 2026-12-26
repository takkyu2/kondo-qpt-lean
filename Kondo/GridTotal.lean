module

public import Kondo.GridCert0
public import Kondo.GridCert1
public import Kondo.GridCert2
public import Kondo.GridCert3
public import Kondo.GridCert4
public import Kondo.GridCert5
public import Kondo.GridCert6
public import Kondo.GridCert7
public import Kondo.GridCert8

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

def total9 (f : ℕ → ℕ) := Reverse.addUp (fun i => row i f) 9
theorem total9_eq (f : ℕ → ℕ) : total9 f = 0 + row 0 f + row 1 f + row 2 f + row 3 f + row 4 f + row 5 f + row 6 f + row 7 f + row 8 f := rfl

theorem sumGrid1 :
    total9 money = 5007267050 := by
  rw [total9_eq,row0.1,row1.1,row2.1,row3.1,row4.1,row5.1,row6.1,row7.1,row8.1]

theorem sumGrid2 :
    total9 (cost 2) = 254513162500511035469724266045649578067374965383599091471089664 := by
  rw [total9_eq,row0.2.1,row1.2.1,row2.2.1,row3.2.1,row4.2.1,row5.2.1,row6.2.1,row7.2.1,row8.2.1]

theorem sumGrid3 :
    total9 (cost 3) = 54252458488408349099830881238708829339114941245483647943725108116816662626304000000000000000 := by
  rw [total9_eq,row0.2.2.1,row1.2.2.1,row2.2.2.1,row3.2.2.1,row4.2.2.1,row5.2.2.1,row6.2.2.1,row7.2.2.1,row8.2.2.1]

theorem sumGrid4 :
    total9 (cost 4) = 13230120204237234169568616999359380008052462431711685691619649538793003210596062562539944576909566054934563107770206257152 := by
  rw [total9_eq,row0.2.2.2.1,row1.2.2.2.1,row2.2.2.2.1,row3.2.2.2.1,row4.2.2.2.1,row5.2.2.2.1,row6.2.2.2.1,row7.2.2.2.1,row8.2.2.2.1]

theorem sumGrid5 :
    total9 (cost 5) = 3032411593076562283186811348308870514697260430145310197412429583704648308487053362035741127381687983170174910639300430463292646249578731929600000000000 := by
  rw [total9_eq,row0.2.2.2.2,row1.2.2.2.2,row2.2.2.2.2,row3.2.2.2.2,row4.2.2.2.2,row5.2.2.2.2,row6.2.2.2.2,row7.2.2.2.2,row8.2.2.2.2]

end Grid

end Kondo
