module

public import Kondo.RadialMid
public import Kondo.RadialScoreSum

@[expose] public section

noncomputable section

open Classical Matrix Finset
open Filter Topology NormedSpace
open scoped Matrix Kronecker Matrix.Norms.Operator

namespace Kondo

namespace Radial

open Real DOS Reverse Bloch
open scoped ComplexConjugate

variable {N n m p q : ℕ} [NeZero N] {a b c d u v x y z : ℂ}

def av (x y u v : ℂ) := mean (x-y) (terms x y u) (terms x y v)
def var (x y u v : ℂ) := size (x-y) (terms x y u) (terms x y v) - av x y u v

theorem moment (hn : n+1 < N) (hu : ‖u‖=1) (hv : ‖v‖=1) (x y : ℂ) :
    DOS.avg (fun j : Torus N => left u v j^n * ‖coords x y u v j‖^2) =
      (3/2)*mom N (n+1)*var x y u v + 3*Reverse.delta N n*av x y u v := by
  unfold coords var av
  rw [unshift hn hu hv,summary]

theorem av_pos (x y u v : ℂ) : 0 ≤ av x y u v := by unfold av mean; positivity

end Radial

end Kondo
