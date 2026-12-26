module

public import Kondo.RadialTwist
public import Kondo.BlochPoint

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

def terms (x y u : ℂ) := x*conj u - y*u
def coords (x y u v : ℂ) (j : Torus N) :=
  mode (x-y) (terms x y u) (terms x y v) u v j

theorem unit (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h]; norm_num

theorem first (hu : ‖u‖=1) (hv : ‖v‖=1) (j : Torus N) :
    honeyF j = pivot (conj u*u) (conj v*v) j := by
  rw [pivot,mul_comm (conj u),unit _ hu,mul_comm (conj v),unit _ hv,one_mul,one_mul]
  rfl

variable {k : Torus N}

theorem last (hk : u^2 = root k.1) (hk' : v^2 = root k.2) (j : Torus N) :
    honeyF (j+k) = pivot (u^2) (v^2) j := by
  simp only [honeyF,Prod.fst_add,Prod.snd_add,root_add,pivot,hk,hk']
  ring

theorem middle (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hk : u^2 = root k.1) (hk' : v^2 = root k.2) (x y : ℂ) (j : Torus N) :
    x*honeyF j-y*honeyF (j+k) = coords x y u v j := by
  rw [first hu hv j,last hk hk' j,coords,mode,terms,terms,pivot,pivot]
  ring

theorem divided (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hk : u^2 = root k.1) (hk' : v^2 = root k.2) (x y : ℂ) (j : Torus N) :
    twin x y (honeyF j) (honeyF (j+k)) =
      ‖coords x y u v j‖^2 + ‖coords (conj y) (conj x) u v j‖^2 := by
  rw [twin,← Complex.norm_conj (y*conj _ - x*conj _),map_sub,map_mul,map_mul,
    starRingEnd_self_apply,starRingEnd_self_apply,middle hu hv hk hk',middle hu hv hk hk']

end Radial

end Kondo
